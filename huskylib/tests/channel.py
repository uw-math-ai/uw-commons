"""A Discord destination with two distinct service principals, using the real SQL board."""

from datetime import UTC, datetime
from itertools import count

from board import admin
from board.channels.config import connect
from board.core import Credential
from moderator.intent import local_plan


class Channel:
    def __init__(self, team, channel="200", **options):
        self.team = team
        self.ids = count(1000)
        self.destination = {"guild_id": "100", "channel_id": channel}
        with team.connect() as conn:
            config = connect(
                conn,
                "husky",
                **self.destination,
                topic="Compare editions",
                operator="Mina",
                lead="Mentor",
                alternate="Leo",
                **options,
            )
        self.config = config
        self.thread = config["thread_id"]
        self.connector = "bridge" + channel
        self.moderator = "moderator" + channel
        for name, key in [(self.connector, "connector_token"), (self.moderator, "moderator_token")]:
            team.keys[name] = Credential(digest=admin.digest(config[key]))

    def sql(self, query, *args):
        with self.team.connect() as conn:
            cur = conn.execute(query, args or None)
            if cur.description:
                return cur.fetchall()

    def read(self, op="resume_channel", **data):
        name = (
            self.connector
            if op in ("pending_delivery", "prepare_delivery", "get_channel_position")
            else self.moderator
        )
        return self.team(name, op, **self.destination, **data)

    def write(self, op, **data):
        name = (
            self.connector
            if op
            in ("record_channel_event", "record_history_scan", "claim_delivery", "report_delivery")
            else self.moderator
        )
        return self.team.write(name, op, **self.destination, **data)

    def say(self, text, mid="101", user="901", name="Ari", **kwargs):
        return self.write(
            "record_channel_event",
            event=kwargs.pop("event", "create"),
            changed_at=kwargs.pop("changed_at", datetime.now(UTC)),
            author_type=kwargs.pop("author_type", "human"),
            message_id=mid,
            author_id=user,
            author_name=name,
            direct=kwargs.pop("direct", True),
            text=text,
            **kwargs,
        )

    def review(self, **kwargs):
        start = self.write("begin_moderator_review")
        if start["status"] == "idle":
            return []
        lease = start["lease_id"]
        results = []
        if start["interpret"]:
            for message in self.read()["pending"]:
                ctx = self.read()
                msg = next(m for m in ctx["pending"] if m["message_id"] == message["message_id"])
                plan = local_plan(msg, ctx)
                results.append(
                    self.write(
                        "relay_direction",
                        lease_id=lease,
                        message_id=msg["message_id"],
                        revision=msg["revision"],
                        plan=plan.model_dump(mode="json"),
                    )
                )
        self.write("finish_moderator_review", lease_id=lease, **kwargs)
        return results

    def claim(self):
        item = self.write("claim_delivery")
        return {k: item[k] for k in ("delivery_id", "lease_id")} if "delivery_id" in item else {}

    def send(self):
        lease = self.claim()
        assert lease
        payload = self.read("prepare_delivery", **lease)
        sent = payload["status"] == "send"
        self.write(
            "report_delivery",
            **lease,
            outcome="confirmed" if sent else payload["status"],
            discord_id=str(next(self.ids)) if sent else None,
        )
        return payload
