import asyncio
import time
from datetime import UTC, datetime, timedelta
from types import SimpleNamespace

import httpx
import jwt
import pytest
from cryptography.hazmat.primitives.asymmetric import ec

from board import admin
from board.auth import Auth
from board.core import Error, Write, operations, perform
from examples.clients import Direct, agent
from examples.localhost import server
from examples.rehearse import demonstrate


def test_rehearsal(team):
    with server(team.dsn) as url:
        result, case = demonstrate(url, {who: grant["token"] for who, grant in team.people.items()})
    assert result["state"] == "accepted"
    assert [r["name"] for r in case["work"]] == ["Pip", "Jun"]


def test_read_only_client(team):
    with team.connect() as conn:
        reader = admin.grant(conn, "husky", "Pip", "agent", "new-reader", [], operator="Mina")

    async def check(url):
        async with agent(url, reader["token"]) as client:
            assert client.protocol_version == "2026-07-28"
            names = {t.name for t in (await client.list_tools()).tools}
            assert names == {k for k, v in operations.items() if v.permission == "read"}
            assert all(not issubclass(operations[name].model, Write) for name in names)
            assert "preview_change" not in names
            res = await client.call_tool(
                "open_thread",
                {"project_id": "husky", "operation_id": "bad", "title": "T", "body": "Hello"},
            )
            assert res.is_error
            assert res.structured_content["code"] == "not_available"

    with server(team.dsn) as url:
        asyncio.run(check(url))
        direct = Direct(url, reader["token"])
        assert direct.read("list_work")["threads"] == []
        assert (
            direct.call("follow", thread_id=team.thread(), enabled=True, operation_id="1")[0] == 404
        )
        with team.connect() as conn:
            admin.revoke(conn, reader["grant_id"])
        assert direct.call("get_brief")[0] == 401
        assert Direct(url, team.people["Pip"]["token"]).read("get_brief")["name"] == "Pip"


def test_restart_and_access_checks(team):
    params = {"operation_id": "repeat", "title": "Meetings", "body": "Propose a comparison"}
    token = team.people["Mina"]["token"]
    with server(team.dsn) as url:
        first = Direct(url, token).write("open_thread", **params)
    with server(team.dsn) as url:
        client = Direct(url, token)
        assert client.write("open_thread", **params) == first
        assert len(client.read("list_work")["threads"]) == 1
        with httpx.Client(base_url=url, trust_env=False) as http:
            body = {"project_id": "husky"}
            assert http.post("/v1/operations/get_brief", json=body).status_code == 401
            assert http.post("/mcp", json={}).status_code == 401
            http.headers["Authorization"] = "Bearer " + token
            assert http.post("/mcp", json={}).status_code == 404
            for headers in ({"Origin": "https://unrelated.example"}, {"Host": "another.example"}):
                assert (
                    http.post("/v1/operations/get_brief", json=body, headers=headers).status_code
                    == 403
                )
            response = http.post("/v1/operations/get_brief", json={**body, "actor_id": "not-me"})
            assert response.status_code == 422 and "not-me" not in response.text
            assert http.post("/v1/operations/post", json={"body": "x" * 300000}).status_code == 413
            assert len(http.get("/openapi.json").json()["paths"]) == len(operations)


def test_provider_token_cannot_exceed_grant(team, monkeypatch):
    issuer = "https://identity.example"
    origin = "https://board.example"
    auth = Auth(origin, issuer, issuer + "/keys")
    key = ec.generate_private_key(ec.SECP256R1())
    monkeypatch.setattr(
        auth.jwks, "get_signing_key_from_jwt", lambda _: SimpleNamespace(key=key.public_key())
    )
    with team.connect() as conn:
        admin.grant(
            conn,
            "husky",
            "Pip",
            "agent",
            "external",
            ["post"],
            operator="Mina",
            issuer=issuer,
            subject="operator-1",
        )
        claims = {
            "sub": "operator-1",
            "client_id": "external",
            "iss": issuer,
            "aud": origin + "/mcp",
            "exp": int(time.time() + 60),
            "iat": int(time.time()),
            "scope": "read decide",
        }

        def verify(**changes):
            token = jwt.encode({**claims, **changes}, key, algorithm="ES256")
            return auth.verify("Bearer " + token)

        result = perform(conn, verify(), "get_brief", {"project_id": "husky"})
        assert result["permissions"] == ["read"]
        for change in (
            {"aud": "other"},
            {"exp": 0},
            {"iss": "https://unrelated.example"},
            {"client_id": "other"},
            {"sub": "other"},
        ):
            with pytest.raises(Error, match="Sign in"):
                perform(conn, verify(**change), "get_brief", {"project_id": "husky"})
        with pytest.raises(Error, match="unavailable"):
            perform(conn, verify(), "decide_result", {})
        with pytest.raises(Error, match="unavailable"):
            perform(conn, verify(), "post", {})


def test_default_access_fails_closed(team):
    with pytest.raises(ValueError, match="identity provider"):
        Auth("https://board.example")
    with team.connect() as conn:
        with pytest.raises(ValueError, match="actions allowed"):
            admin.grant(conn, "husky", "Pip", "agent", "bot", ["lead"], operator="Mina")
        expired = admin.grant(
            conn,
            "husky",
            "Jun",
            "agent",
            "old",
            ["post"],
            operator="Leo",
            expires_at=datetime.now(UTC) - timedelta(minutes=1),
        )
    with server(team.dsn) as url:
        assert Direct(url, expired["token"]).call("get_brief")[0] == 401


def test_hosted_discovery_uses_configured_provider(team):
    from fastapi.testclient import TestClient

    from board.web import create_app

    origin = "https://board.example"
    issuer = "https://identity.example"
    auth = Auth(origin, issuer, issuer + "/keys")
    with TestClient(create_app(team.dsn, auth), base_url=origin) as client:
        challenge = client.post("/mcp", json={})
        assert challenge.status_code == 401
        assert challenge.headers["www-authenticate"] == auth.challenge
        metadata = client.get("/.well-known/oauth-protected-resource/mcp").json()
        assert metadata["resource"] == origin + "/mcp"
        assert metadata["authorization_servers"] == [issuer]
        assert client.get("/").status_code == 404
        assert client.get("/board.js").status_code == 404
        paths = client.get("/openapi.json").json()["paths"]
        for name, op in operations.items():
            assert op.description
            path = paths[f"/v1/operations/{name}"]["post"]
            result = path["responses"]["200"]["content"]["application/json"]["schema"]
            assert bool("receipt_id" in result["required"]) == issubclass(op.model, Write)
