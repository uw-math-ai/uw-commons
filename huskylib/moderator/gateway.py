"""Discord gateway and history adapter. Only exact configured channels or threads are in scope."""

import asyncio
import logging
import re
from datetime import datetime

import aiohttp
import discord

from .client import BoardError
from .service import Inaccessible, Moderator, Uncertain

log = logging.getLogger(__name__)
NETWORK = (aiohttp.ClientError, discord.DiscordException, OSError, TimeoutError)
DIRECT = re.compile(
    r"(?i)^(?:(?:hey|also|and)[, ]+)?(?:please|can|could|would|will|check|compare|look|find|verify|read|explain|ask|tell|invite|give|add|help|review|try|report|post|run|show|let|stop|pause|cancel|urgent|i need)\b"
)


def human(message):
    return (
        message.guild is not None
        and not message.author.bot
        and not message.author.system
        and message.webhook_id is None
        and not message.message_snapshots
        and message.type in (discord.MessageType.default, discord.MessageType.reply)
    )


def event(message, bot_id):
    if not human(message) or message.author.id == bot_id:
        return None
    reference = message.reference
    parent = None
    if (
        reference
        and reference.channel_id == message.channel.id
        and reference.message_id
        and reference.guild_id in (None, message.guild.id)
    ):
        parent = str(reference.message_id)
    text = message.content.strip()
    mentioned = bool(re.match(rf"^<@!?{bot_id}>", text))
    text = re.sub(rf"^<@!?{bot_id}>[, ]*", "", text)
    if not text and not message.edited_at:
        return None
    return {
        "event": "edit" if message.edited_at else "create",
        "message_id": str(message.id),
        "changed_at": (message.edited_at or message.created_at).isoformat(),
        "author_id": str(message.author.id),
        "author_type": "human",
        "author_name": message.author.display_name[:180],
        "reply_to": parent,
        "text": text,
        "direct": bool(mentioned or DIRECT.search(text)),
    }


class Transport:
    def __init__(self, client, config):
        self.client = client
        self.guild_id = int(config["guild_id"])
        self.channel_id = int(config["channel_id"])
        self.channel = None

    def validate(self, channel):
        if not isinstance(channel, (discord.TextChannel, discord.Thread)):
            raise Inaccessible()
        if (
            channel.id != self.channel_id
            or channel.guild.id != self.guild_id
            or not channel.guild.me
        ):
            raise Inaccessible()
        permissions = channel.permissions_for(channel.guild.me)
        thread = isinstance(channel, discord.Thread)
        if (
            not permissions.view_channel
            or not permissions.read_message_history
            or not (permissions.send_messages_in_threads if thread else permissions.send_messages)
            or (thread and (channel.archived or channel.locked))
        ):
            raise Inaccessible()

    async def check(self):
        try:
            channel = await self.client.fetch_channel(self.channel_id)
            self.validate(channel)
            if isinstance(channel, discord.Thread) and channel.is_private():
                await channel.fetch_member(self.client.user.id)
        except NETWORK:
            raise Inaccessible() from None
        self.channel = channel

    async def inspect(self):
        """Test read access without storing or posting anything."""
        await self.check()
        try:
            sample = [
                m
                async for m in self.channel.history(limit=100)
                if human(m) and m.content and self.client.user not in m.mentions
            ]
        except NETWORK:
            raise Inaccessible() from None
        return {
            "ordinary": bool(sample),
            "reply": any(m.reference for m in sample),
            "edit": any(m.edited_at for m in sample),
        }

    async def fetch(self, mid):
        try:
            message = await self.channel.fetch_message(int(mid))
            return event(message, self.client.user.id)
        except discord.NotFound as exc:
            # Unknown Message is conclusive. An unknown channel is a loss of access.
            if exc.code == 10008:
                raise LookupError() from None
            raise Inaccessible() from None
        except NETWORK:
            raise Inaccessible() from None

    async def history(self, position):
        after = (
            discord.Object(id=int(position["through"]))
            if position["through"]
            else datetime.fromisoformat(position["created_at"])
        )
        try:
            async for message in self.channel.history(limit=None, after=after, oldest_first=True):
                yield str(message.id), event(message, self.client.user.id)
        except NETWORK:
            raise Inaccessible() from None

    async def find(self, marker):
        try:
            async for message in self.channel.history(limit=100):
                if (
                    message.author.id == self.client.user.id
                    and message.webhook_id is None
                    and (
                        message.content.endswith(f"`{marker}`")
                        or message.content.endswith(f"&reply={marker}>)")
                    )
                ):
                    return str(message.id)
        except NETWORK:
            raise Inaccessible() from None
        return None

    async def send(self, payload):
        self.validate(self.channel)
        reference = None
        if payload["reply_to"]:
            reference = discord.MessageReference(
                message_id=int(payload["reply_to"]),
                channel_id=self.channel_id,
                guild_id=self.guild_id,
                fail_if_not_exists=True,
            )
        try:
            async with asyncio.timeout(25):
                sent = await self.channel.send(
                    payload["text"],
                    reference=reference,
                    mention_author=False,
                    allowed_mentions=discord.AllowedMentions.none(),
                    nonce=payload["marker"],
                    suppress_embeds=True,
                )
            return str(sent.id)
        except (discord.Forbidden, discord.NotFound):
            raise Inaccessible() from None
        except NETWORK:
            raise Uncertain() from None


class Gateway(discord.Client):
    def __init__(self, session, url, configs, interpreter=None, *, check_only=False):
        intents = discord.Intents.none()
        intents.guilds = True
        intents.guild_messages = True
        intents.message_content = True
        super().__init__(
            intents=intents, allowed_mentions=discord.AllowedMentions.none(), max_messages=None
        )
        self.targets = {}
        for config in configs:
            key = (int(config["guild_id"]), int(config["channel_id"]))
            if key in self.targets:
                raise ValueError("List each Discord channel only once.")
            self.targets[key] = Moderator(
                session, url, config, Transport(self, config), interpreter
            )
        self.check_only = check_only
        self.checked = False
        self.jobs = {}

    async def verify(self):
        success = True
        for mod in self.targets.values():
            try:
                await mod.bridge.read("get_channel_position")
                await mod.board.read("get_moderator_clock")
                result = await mod.transport.inspect()
                print(
                    f"Channel {mod.channel} has both board grants and permission to read and reply."
                )
                for kind, found in result.items():
                    print(
                        f"  {kind.capitalize()} message {'seen' if found else 'not seen'} in the last 100 posts."
                    )
                if not result["ordinary"]:
                    success = False
                    print(
                        "  Have a person send an ordinary message without a mention, then check again."
                    )
            except (BoardError, Inaccessible):
                success = False
                print(
                    f"Could not verify channel {mod.channel}. Check the board, grants, channel ID and bot permissions."
                )
        self.checked = success

    async def on_ready(self):
        if self.check_only:
            try:
                await self.verify()
            finally:
                await self.close()
            return
        await self.start_channels()

    async def on_disconnect(self):
        if self.check_only or self.is_closed():
            return
        for mod in self.targets.values():
            mod.synced = False
            mod.rescan = True
            mod.wake.set()

    async def on_resumed(self):
        if not self.check_only:
            await self.start_channels()

    async def start_channels(self):
        for key, mod in self.targets.items():
            if key in self.jobs and not self.jobs[key].done():
                try:
                    await mod.synchronize()
                except BoardError:
                    mod.synced = False
                    mod.rescan = True
                    mod.wake.set()
                continue
            log.info("Checking Discord history for channel %s.", mod.channel)
            self.jobs[key] = asyncio.create_task(self.supervise(mod))

    async def supervise(self, mod):
        while not self.is_closed():
            try:
                await mod.run()
            except Exception as exc:
                # Discord and model error bodies may contain content. Keep only the class.
                log.error(
                    "Channel %s stopped (%s). Retrying in one minute.",
                    mod.channel,
                    type(exc).__name__,
                )
                await asyncio.sleep(60)

    async def close(self):
        for job in self.jobs.values():
            job.cancel()
        await asyncio.gather(*self.jobs.values(), return_exceptions=True)
        await super().close()

    def target(self, guild_id, channel_id):
        if not self.check_only:
            return self.targets.get((guild_id, channel_id))
        return None

    async def on_message(self, message):
        if message.guild and (mod := self.target(message.guild.id, message.channel.id)):
            await mod.record(event(message, self.user.id))

    async def on_raw_message_edit(self, payload):
        if mod := self.target(payload.guild_id, payload.channel_id):
            if not mod.transport.channel:
                await mod.transport.check()
            await mod.refresh(str(payload.message_id))

    async def on_raw_message_delete(self, payload):
        if mod := self.target(payload.guild_id, payload.channel_id):
            await mod.removed(str(payload.message_id))

    async def on_raw_bulk_message_delete(self, payload):
        if mod := self.target(payload.guild_id, payload.channel_id):
            for mid in payload.message_ids:
                await mod.removed(str(mid))

    async def on_error(self, event_method, *args, **kwargs):
        log.error("Missed a Discord event in %s. Rechecking the approved history.", event_method)
        for mod in self.targets.values():
            mod.rescan = True
            mod.wake.set()
