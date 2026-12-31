import asyncio
import json
import os
from datetime import UTC, datetime
from types import SimpleNamespace
from unittest.mock import AsyncMock, MagicMock

import pytest

try:
    import aiohttp
    import discord
    from aiohttp import web
except ImportError:
    pytest.skip("Install the discord extra to test the gateway.", allow_module_level=True)

from examples.localhost import server
from examples.moderate import Conversation, rehearse
from moderator.client import BoardError, endpoint
from moderator.gateway import Gateway, Transport, event
from moderator.model import Interpreter
from moderator.service import Inaccessible, Moderator
from tests.channel import Channel


def sample(**updates):
    data = dict(
        id=102,
        content="Check the older printing.",
        guild=SimpleNamespace(id=100),
        channel=SimpleNamespace(id=200),
        author=SimpleNamespace(id=41, display_name="Alice", bot=False, system=False),
        webhook_id=None,
        reference=None,
        message_snapshots=[],
        type=discord.MessageType.default,
        edited_at=None,
        created_at=datetime.now(UTC),
    )
    return SimpleNamespace(**{**data, **updates})


def test_no_command_or_membership_test():
    human = sample()
    assert event(human, 999)["text"] == "Check the older printing."
    assert event(sample(content="<@999> Find both pages."), 999)["text"] == "Find both pages."
    for obj in (
        sample(guild=None),
        sample(webhook_id=412),
        sample(message_snapshots=["forward"]),
        sample(type=discord.MessageType.pins_add),
        sample(content=""),
    ):
        assert event(obj, 999) is None
    human.author.bot = True
    assert event(human, 999) is None
    reply = sample(
        type=discord.MessageType.reply,
        reference=SimpleNamespace(guild_id=100, channel_id=200, message_id=108),
    )
    assert event(reply, 999)["reply_to"] == "108"
    reply.reference.channel_id = 201
    assert event(reply, 999)["reply_to"] is None


def test_real_http_mcp_and_recovered_delivery(team):
    ch = Channel(team)
    with server(team.dsn) as url:
        asyncio.run(rehearse(url, ch.config, team.people))
    assert len(ch.sql("SELECT * FROM discord_deliveries WHERE state='confirmed'")) == 3


def test_offline_edits_deletes_and_stale_grants(team):
    ch = Channel(team)

    async def scenario(url):
        chat = Conversation()
        async with aiohttp.ClientSession() as http:
            mod = Moderator(http, url, ch.config, chat)
            first = chat.say("Ari", "Find the date.")
            await mod.synchronize()
            await mod.review()
            updated = chat.say("Ari", "Find the volume.", mid=first["message_id"])
            await mod.drain()
            assert not chat.sent
            await mod.review()
            await mod.drain()
            assert len(chat.sent) == 1
            assert "volume" in ch.read()["tasks"][0]["goal"]
            chat.say("Ari", "Check only the preface.", mid=updated["message_id"])
            mod = Moderator(http, url, ch.config, chat)
            await mod.synchronize()
            await mod.review()
            assert "preface" in ch.read()["tasks"][0]["goal"]
            del chat.messages[first["message_id"]]
            await mod.synchronize()
            await mod.drain()
            assert len(chat.sent) == 1 and not ch.read()["messages"]
            ch.sql("UPDATE grants SET revoked_at=now() WHERE 'moderate'=ANY(permissions)")
            with pytest.raises(BoardError):
                await mod.bridge.read("pending_delivery")

    with server(team.dsn) as url:
        asyncio.run(scenario(url))


def test_budget_and_outage_across_restarts(team):
    ch = Channel(team, model_calls=2)
    seen = []

    async def respond(request):
        assert request.headers.get("Authorization") == "Bearer test-model-key"
        body = await request.json()
        seen.append(body)
        if len(seen) == 1:
            return web.Response(status=503)
        return web.json_response(
            {
                "choices": [
                    {
                        "message": {
                            "content": json.dumps(
                                {"intent": "status", "task_id": ch.read()["tasks"][0]["task_id"]}
                            )
                        }
                    }
                ]
            }
        )

    async def scenario(url):
        app = web.Application()
        app.router.add_post("/interpret", respond)
        runner = web.AppRunner(app)
        await runner.setup()
        try:
            site = web.TCPSite(runner, "127.0.0.1", 0)
            await site.start()
            chat = Conversation()
            prior = ch.read()["messages"][0]
            chat.say("Ari", prior["excerpt"], mid=prior["message_id"], user="901")["changed_at"] = (
                prior["changed_at"]
            )
            async with aiohttp.ClientSession() as http:
                interpreter = Interpreter(
                    http,
                    f"http://127.0.0.1:{runner.addresses[0][1]}/interpret",
                    "testing",
                    "test-model-key",
                )
                mod = Moderator(http, url, ch.config, chat, interpreter)
                await mod.synchronize()
                await mod.review()
                assert not seen
                await mod.record(chat.say("Ari", "Any news?"))
                await mod.review()
                assert len(seen) == 1 and ch.read()["pending"]
                assert ch.read("get_moderator_clock")["retry_at"]
                mod = Moderator(http, url, ch.config, chat, interpreter)
                await mod.synchronize()
                await mod.review()
                assert len(seen) == 1
                ch.sql("UPDATE discord_connections SET retry_at=now(),check_at=now()")
                await mod.review()
                await mod.drain()
                assert len(seen) == 2 and len(chat.sent) == 1
                assert not ch.read()["pending"]
                await mod.record(chat.say("Ari", "Can you check another volume?"))
                await mod.review()
                assert len(seen) == 2 and ch.read()["pending"]
                ch.sql("UPDATE discord_connections SET review_at=now()")
                await mod.review()
                assert len(seen) == 2
                await mod.record(chat.say("Sol", "Urgent, pause new work.", user="14"))
                await mod.review()
                await mod.drain()
                assert len(seen) == 2 and len(chat.sent) == 2
                assert len(ch.read()["pending"]) == 1
                assert team("Mentor", "get_governance_brief")["proposals"][0]["action"] == "pause"
        finally:
            await runner.cleanup()

    ch.say("Check the older printing.")
    ch.review()
    ch.send()
    team.write("Mina", "post", thread_id=ch.thread, body="Look at page nine.")
    other = Channel(team, "201")
    other.say("Check a secret passage.")
    other.review()
    with server(team.dsn) as url:
        asyncio.run(scenario(url))
    data = json.dumps(seen)
    for item in ("older printing", "page nine", "Any news?"):
        assert item in data
    for item in (
        "secret passage",
        "test-model-key",
        ch.config["moderator_token"],
        "author_id",
        "permissions",
        "allocations",
    ):
        assert item not in json.dumps(json.loads(seen[0]["messages"][1]["content"]))


def test_discord_adapter_replies_in_local_thread_without_pings(team):
    ch = Channel(team)

    async def scenario():
        client = SimpleNamespace(user=SimpleNamespace(id=999))
        transport = Transport(client, ch.config)
        thread = MagicMock(spec=discord.Thread)
        thread.guild = SimpleNamespace(id=100, me=SimpleNamespace(id=999))
        thread.id = 200
        thread.archived = thread.locked = False
        thread.permissions_for.return_value = SimpleNamespace(
            view_channel=True, read_message_history=True, send_messages_in_threads=True
        )
        thread.send = AsyncMock(return_value=SimpleNamespace(id=678))
        client.fetch_channel = AsyncMock(return_value=thread)
        thread.is_private.return_value = True
        await transport.check()
        thread.fetch_member.assert_awaited_once_with(999)
        payload = {"reply_to": "123", "marker": "abc", "text": "@everyone"}
        assert await transport.send(payload) == "678"
        args = thread.send.await_args.kwargs
        assert (
            not args["mention_author"]
            and args["nonce"] == "abc"
            and args["reference"].channel_id == 200
        )
        assert args["allowed_mentions"].to_dict() == {"parse": []}
        thread.archived = True
        with pytest.raises(Inaccessible):
            await transport.send(payload)
        async with aiohttp.ClientSession() as session:
            gateway = Gateway(session, "http://127.0.0.1:8000", [ch.config])
            assert gateway.intents.message_content and gateway.intents.guild_messages
            assert not gateway.intents.dm_messages and not gateway.intents.members
            gateway._connection.user = client.user
            mod = gateway.target(100, 200)
            mod.record = AsyncMock()
            await gateway.on_message(sample(channel=SimpleNamespace(id=300)))
            await gateway.on_message(sample(guild=SimpleNamespace(id=102)))
            mod.record.assert_not_awaited()
            await gateway.on_message(sample())
            mod.record.assert_awaited_once()
            await gateway.close()

    asyncio.run(scenario())


def test_bad_service_endpoints():
    for url in (
        "http://example.org",
        "https://name:pass@example.org",
        "https://example.org?token=123",
    ):
        with pytest.raises(ValueError):
            endpoint(url)


@pytest.mark.skipif(
    os.getenv("TEST_DATABASE_URL") is not None, reason="Uses local PostgreSQL binaries."
)
def test_local_starter_keeps_a_project_without_discord(tmp_path):
    from examples.clients import Direct
    from moderator.local import pilot

    directory = tmp_path / "pilot"
    with pilot(directory, guild="987", channel="654", port=0) as (url, cfg):
        token = (directory / "lead.token").read_text()
        assert (directory / "discord.json").stat().st_mode & 0o777 == 0o600
        assert (directory / "lead.token").stat().st_mode & 0o777 == 0o600
        assert "BOT_TOKEN" not in (directory / "discord.json").read_text()
        client = Direct(url, token)
        client.write("post", thread_id=cfg["thread_id"], body="Pick up here next time.")
        assert client.read("get_brief")["name"] == "Pilot lead"
        assert sum(a["minutes"] for a in client.read("get_brief")["allocations"]) == 0
    with pilot(directory, port=0) as (url, reopened):
        assert reopened == cfg
        result = Direct(url, token).read("read_thread", thread_id=cfg["thread_id"])
        assert result["posts"][-1]["body"] == "Pick up here next time."


def test_hosted_identities_use_separate_tokens_and_honor_board_grants(team, monkeypatch):
    import time
    from contextlib import asynccontextmanager

    import jwt
    from cryptography.hazmat.primitives.asymmetric import ec
    from fastapi.testclient import TestClient

    from board.auth import Auth
    from board.channels.config import connect
    from board.web import create_app
    from moderator.client import BoardClient

    url = "https://board.example"
    issuer = "https://issuer.example"
    auth = Auth(url, issuer, issuer + "/keys")
    private = ec.generate_private_key(ec.SECP256R1())
    monkeypatch.setattr(
        auth.jwks, "get_signing_key_from_jwt", lambda _: SimpleNamespace(key=private.public_key())
    )
    monkeypatch.setenv("HUSKY_TOKEN_URL", issuer + "/token")
    monkeypatch.setenv("HUSKY_CONNECTOR_SECRET", "trial-connector")
    monkeypatch.setenv("HUSKY_MODERATOR_SECRET", "trial-moderator")
    with team.connect() as conn:
        config = connect(
            conn,
            "husky",
            guild_id="140",
            channel_id="930",
            operator="Mina",
            lead="Mentor",
            topic="A remote client",
            issuer=issuer,
            connector_client="c1",
            connector_subject="identity-one",
            moderator_client="c2",
            moderator_subject="identity-two",
        )
    assert "token" not in str(config) and "secret" not in str(config)
    requests = []

    class Session:
        @asynccontextmanager
        async def post(self, address, **options):
            assert not options["allow_redirects"]
            credentials = options["headers"]["Authorization"]
            if address == issuer + "/token":
                assert credentials.startswith("Basic ")
                data = options["data"]
                assert (
                    data["resource"] == url + "/mcp" and data["grant_type"] == "client_credentials"
                )
                scope = data["scope"]
                requests.append(scope)
                pairs = {"bridge": ("c1", "identity-one"), "moderate": ("c2", "identity-two")}
                client, sub = pairs[scope]
                claims = {
                    "iss": issuer,
                    "aud": url + "/mcp",
                    "client_id": client,
                    "sub": sub,
                    "scope": scope + " lead read",
                    "iat": int(time.time()),
                    "exp": int(time.time() + 120),
                }
                token = jwt.encode(claims, private, algorithm="ES256")
                result = {"access_token": token, "token_type": "Bearer", "expires_in": 120}
                status = 200
            else:
                assert address.startswith(url + "/v1/operations/") and credentials.startswith(
                    "Bearer "
                )
                response = http.post(address, json=options["json"], headers=options["headers"])
                status, result = response.status_code, response.json()
            yield SimpleNamespace(status=status, json=AsyncMock(return_value=result))

    async def verify():
        session = Session()
        bridge = BoardClient(session, url, config, "connector")
        mod = BoardClient(session, url, config, "moderator")
        assert not (await bridge.read("get_channel_position"))["history_gap"]
        assert not (await mod.read("resume_channel"))["messages"]
        with pytest.raises(BoardError, match="not_available"):
            await mod.read("get_channel_position")
        with pytest.raises(BoardError, match="not_available"):
            await bridge.read("resume_channel")
        response = http.post(
            "/v1/operations/get_brief",
            json={"project_id": "husky"},
            headers={"Authorization": "Bearer " + mod.service.token},
        )
        assert response.status_code == 404 and response.json()["code"] == "not_available"
        assert requests == ["bridge", "moderate"]
        mod.service.until = 0
        await mod.read("resume_channel")
        assert requests == ["bridge", "moderate", "moderate"]

    with TestClient(create_app(team.dsn, auth), base_url=url) as http:
        asyncio.run(verify())


def test_preflight_reads_an_unmentioned_reply_and_edit_without_posting(team, capsys):
    ch = Channel(team)

    async def history(**kwargs):
        assert kwargs == {"limit": 100}
        yield sample(
            mentions=[],
            reference=SimpleNamespace(message_id=100),
            type=discord.MessageType.reply,
            edited_at=datetime.now(UTC),
        )

    async def verify(url):
        async with aiohttp.ClientSession() as session:
            bot = Gateway(session, url, [ch.config], check_only=True)
            bot._connection.user = SimpleNamespace(id=999)
            channel = MagicMock(spec=discord.TextChannel)
            channel.id = 200
            channel.guild = SimpleNamespace(id=100, me=bot.user)
            channel.permissions_for.return_value = SimpleNamespace(
                view_channel=True, read_message_history=True, send_messages=True
            )
            channel.history = history
            channel.send = AsyncMock()
            bot.fetch_channel = AsyncMock(return_value=channel)
            await bot.on_message(sample())
            await bot.on_ready()
            channel.send.assert_not_awaited()
            assert bot.checked

    with server(team.dsn) as url:
        asyncio.run(verify(url))
    output = capsys.readouterr().out
    assert output.count("message seen") == 3
    assert not ch.sql("SELECT * FROM discord_messages")


def test_history_permission_failure_preserves_position_and_open_work(team):
    ch = Channel(team)
    chat = Conversation()

    async def verify(url):
        async with aiohttp.ClientSession() as session:
            mod = Moderator(session, url, ch.config, chat)
            original = chat.say("Ari", "Find the printing.")
            assert await mod.synchronize()
            await mod.review()
            position = ch.read("get_channel_position")
            assert position["through"] == original["message_id"]
            chat.fetch = AsyncMock(side_effect=Inaccessible())
            assert not await mod.synchronize()
            assert ch.read()["history_gap"]
            assert ch.read("get_channel_position")["through"] == position["through"]
            assert ch.read()["promises"] and not chat.sent
            chat.fetch = AsyncMock(return_value=original)
            assert await mod.synchronize()
            assert not ch.read()["history_gap"]
            await mod.drain()
            assert len(chat.sent) == 1

    with server(team.dsn) as url:
        asyncio.run(verify(url))
