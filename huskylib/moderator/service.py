"""Turn due checks and human messages into board actions. Delivery can run independently."""

import asyncio
import logging
from datetime import UTC, datetime

from .client import BoardClient, BoardError
from .intent import DISCUSSION, Plan, local_plan, urgent
from .model import Unavailable

log = logging.getLogger(__name__)


class Inaccessible(Exception):
    """The destination or message cannot be checked. Do not assume it was deleted."""


class Uncertain(Exception):
    """A send may have reached Discord. Never retry it on that assumption."""


class Moderator:
    def __init__(self, session, url, config, transport, interpreter=None):
        self.bridge = BoardClient(session, url, config, "connector")
        self.board = BoardClient(session, url, config, "moderator")
        self.transport = transport
        self.interpreter = interpreter
        self.wake = asyncio.Event()
        self.history_lock = asyncio.Lock()
        self.channel = config["channel_id"]
        self.synced = False
        self.rescan = False

    async def record(self, event):
        if event is None:
            return
        result = await self.bridge.write("record_channel_event", **event)
        if result["status"] != "ignored":
            self.wake.set()

    async def removed(self, mid):
        await self.record(
            {
                "event": "delete",
                "author_type": "human",
                "message_id": mid,
                "changed_at": datetime.now(UTC).isoformat(),
            }
        )

    async def refresh(self, mid, seen=None):
        try:
            latest = await self.transport.fetch(mid)
        except LookupError:
            await self.removed(mid)
        else:
            if latest and (
                not seen
                or datetime.fromisoformat(latest["changed_at"]) > datetime.fromisoformat(seen)
            ):
                await self.record(latest)

    async def synchronize(self):
        async with self.history_lock:
            self.synced = False
            position = await self.bridge.read("get_channel_position")
            through = position["through"]
            tracked = set(position["tracked"])
            try:
                await self.transport.check()
                async for mid, entry in self.transport.history(position):
                    await self.record(entry)
                    tracked.discard(mid)
                    if int(mid) > int(through or 0):
                        through = mid
                # Edits and deletions are absent from the create stream. Fetch each saved
                # source explicitly when it was not part of the interval we just read.
                for mid in sorted(tracked, key=int, reverse=True):
                    await self.refresh(mid, position["tracked"][mid])
            except Inaccessible:
                await self.bridge.write("record_history_scan", gap=True)
                self.synced = False
                log.warning(
                    "Channel %s needs a history check. No new messages will be sent.", self.channel
                )
                return False
            await self.bridge.write("record_history_scan", through=through)
            self.synced = True
            self.wake.set()
            return True

    async def interpret(self, entry, context, lease):
        basic = local_plan(entry, context)
        # Human safety warnings, corrections and the scope of a proposal must not
        # depend on the availability of a model.
        if (
            not context["allow_model"]
            or entry["shortened"]
            or urgent(entry["excerpt"])
            or DISCUSSION.search(entry["excerpt"].casefold())
            or basic.intent in ("extension", "governance", "ruling")
        ):
            return basic
        if not self.interpreter:
            raise Unavailable()
        result = await self.board.write("reserve_interpretation", lease_id=lease)
        if result["status"] != "reserved":
            return None
        return await self.interpreter.interpret(entry, context)

    async def review(self):
        if not (await self.board.read("get_moderator_clock"))["due"]:
            return
        start = await self.board.write("begin_moderator_review")
        if start["status"] != "ready":
            return
        lease = start["lease_id"]
        outcome = "complete"
        try:
            if not start["interpret"]:
                return
            loop = asyncio.get_running_loop()
            until = loop.time() + 55
            context = await self.board.read("resume_channel")
            batch = [m["message_id"] for m in context["pending"]]
            for index, mid in enumerate(batch):
                if loop.time() >= until:
                    break
                if index:
                    # A previous message in this batch may have created the task this one refers to.
                    context = await self.board.read("resume_channel")
                entry = next((x for x in context["pending"] if x["message_id"] == mid), None)
                if not entry:
                    continue
                if (start["urgent_only"] or outcome != "complete") and not entry["urgent"]:
                    continue
                try:
                    plan = await self.interpret(entry, context, lease)
                    if plan is None:
                        outcome = "exhausted"
                        continue
                    await self.relay(lease, entry, plan)
                except Unavailable:
                    outcome = "unavailable"
                except BoardError as error:
                    if error.code != "stale_input":
                        raise
            if outcome != "complete":
                log.warning(
                    "Channel %s has pending interpretations. The model is %s.",
                    self.channel,
                    outcome,
                )
        finally:
            await self.board.write("finish_moderator_review", lease_id=lease, outcome=outcome)

    async def relay(self, lease, entry, plan: Plan):
        return await self.board.write(
            "relay_direction",
            lease_id=lease,
            message_id=entry["message_id"],
            revision=entry["revision"],
            plan=plan.model_dump(mode="json"),
        )

    async def deliver(self, claim):
        lease = {key: claim[key] for key in ("lease_id", "delivery_id")}
        verifying = claim["status"] == "verify"
        posted = None
        try:
            await self.transport.check()
            if not verifying and claim.get("message_id"):
                await self.refresh(claim["message_id"], claim.get("changed_at"))
            payload = await self.bridge.read("prepare_delivery", **lease)
            outcome = payload["status"]
            if outcome == "verify":
                posted = await self.transport.find(payload["marker"])
                outcome = "confirmed" if posted else "uncertain"
            elif outcome == "send":
                posted = await self.transport.send(payload)
                outcome = "confirmed"
        except Uncertain:
            outcome = "uncertain"
        except Inaccessible:
            outcome = "uncertain" if verifying else "failed"
        await self.bridge.write("report_delivery", **lease, outcome=outcome, discord_id=posted)
        if outcome == "failed" or (verifying and outcome == "uncertain"):
            log.warning(
                "Inspect delivery %s in channel %s with board discord-status.",
                claim["delivery_id"],
                self.channel,
            )
        return outcome

    async def drain(self):
        if not (await self.bridge.read("pending_delivery"))["due"]:
            return
        for _ in range(12):
            claim = await self.bridge.write("claim_delivery")
            if claim["status"] not in ("send", "verify"):
                return
            if await self.deliver(claim) in ("defer", "failed"):
                return

    async def run(self):
        loop = asyncio.get_running_loop()
        next_scan = 0
        backoff = 2
        while True:
            self.wake.clear()
            try:
                if self.rescan or loop.time() >= next_scan:
                    self.rescan = False
                    self.synced = await self.synchronize()
                    next_scan = loop.time() + (900 if self.synced else 45)
                if self.synced:
                    await self.review()
                    await self.drain()
                backoff = 2
            except (BoardError, Inaccessible) as exc:
                code = exc.code if isinstance(exc, BoardError) else "inaccessible"
                log.warning(
                    "Channel %s needs attention (%s). Retrying in %s seconds.",
                    self.channel,
                    code,
                    backoff,
                )
                next_scan = 0
                await asyncio.sleep(backoff)
                backoff = min(300, backoff * 2)
                continue
            try:
                await asyncio.wait_for(self.wake.wait(), timeout=2 if self.synced else 45)
            except TimeoutError:
                pass
