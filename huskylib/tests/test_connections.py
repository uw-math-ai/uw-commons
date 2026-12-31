"""Exercise the same MCP authorization endpoints used by Codex and Claude."""

from urllib.parse import urlsplit
from uuid import uuid4

import pytest

from board import admin
from board.access import grants, uw

from .portal import ORIGIN, RESOURCE, challenge, params

CODEX = "http://127.0.0.1:9012/callback"
CLAUDE_CODE = "http://localhost:18202/callback"
REGISTRATION = {
    "client_name": "Codex",
    "token_endpoint_auth_method": "none",
    "redirect_uris": [CODEX],
    "grant_types": ["authorization_code", "refresh_token"],
    "response_types": ["code"],
}


class Connection:
    def __init__(self, client, callback=CODEX, *, origin=ORIGIN):
        self.client = client
        self.verifier = uw.secret()
        self.redirect = callback
        if callback == CODEX:
            res = client.post("/register", json=REGISTRATION)
            assert res.status_code == 201 and "client_secret" not in res.json()
            self.client_id = res.json()["client_id"]
        else:
            self.client_id = "husky-claude" if callback == grants.CLOUD else "husky-claude-code"
        self.args = dict(
            response_type="code",
            client_id=self.client_id,
            redirect_uri=callback,
            state=uw.secret(),
            code_challenge=challenge(self.verifier),
            code_challenge_method="S256",
            resource=origin + "/mcp",
            scope="board",
        )
        request = client.get("/authorize", params=self.args)
        assert request.status_code == 302
        self.location = request.headers["location"]
        assert self.location.startswith(origin + "/#connect=")
        self.handle = self.location.split("=")[1]

    def preview(self, headers):
        return self.client.post("/browser/preview", headers=headers, json={"handle": self.handle})

    def approve(self, headers, **options):
        data = dict(request=self.handle, approve=True, project_id="husky") | options
        return self.client.post("/browser/consent", headers=headers, json=data)

    def code(self, headers, **options):
        reply = self.approve(headers, **options)
        assert reply.status_code == 200
        url = reply.json()["url"]
        assert url.startswith(self.redirect + "?")
        query = params(url)
        assert query["state"] == self.args["state"]
        return dict(
            grant_type="authorization_code",
            client_id=self.client_id,
            code=query["code"],
            code_verifier=self.verifier,
            resource=RESOURCE,
            redirect_uri=self.redirect,
        )

    def connect(self, headers, **options):
        data = self.code(headers, **options)
        res = self.client.post("/token", data=data)
        assert res.status_code == 200
        return res.json()

    def refresh(self, tokens, **kw):
        return self.client.post(
            "/token",
            data=dict(
                grant_type="refresh_token",
                client_id=self.client_id,
                refresh_token=tokens["refresh_token"],
                resource=RESOURCE,
            )
            | kw,
        )


def rpc(client, tokens, method="tools/list", **arguments):
    return client.post(
        "/mcp",
        headers={
            "Authorization": "Bearer " + tokens["access_token"],
            "MCP-Protocol-Version": "2025-06-18",
            "Accept": "application/json, text/event-stream",
        },
        json={"jsonrpc": "2.0", "id": 1, "method": method, "params": arguments},
    )


def call(client, tokens, name, **arguments):
    reply = rpc(
        client, tokens, "tools/call", name=name, arguments={"project_id": "husky"} | arguments
    )
    assert reply.status_code == 200
    return reply.json()["result"]


def connections(client):
    return client.get("/browser/session").json()["projects"][0]["connections"]


@pytest.mark.parametrize(
    "callback,application",
    [(CODEX, "codex"), (CLAUDE_CODE, "claude-code"), (grants.CLOUD, "claude")],
)
def test_one_human_and_one_agent_with_different_authority(portal, team, callback, application):
    with portal.browser() as client:
        reply = client.post("/mcp", json={})
        assert reply.status_code == 401
        assert (
            ORIGIN + "/.well-known/oauth-protected-resource/mcp"
            in reply.headers["www-authenticate"]
        )
        assert client.get("/.well-known/oauth-protected-resource/mcp").json()[
            "authorization_servers"
        ] == [ORIGIN]
        metadata = client.get("/.well-known/oauth-authorization-server").json()
        assert metadata["code_challenge_methods_supported"] == ["S256"]
        flow = Connection(client, callback)
        destination = "#connect=" + flow.handle
        assert flow.preview({}).status_code == 401
        headers = portal.login(client, destination=destination)
        assert flow.preview(headers).json()["projects"] == []
        portal.admit(permissions=["post", "decide", "lead"])
        info = flow.preview(headers).json()
        assert info["application"] == application and info["callback"] == callback
        assert [a["name"] for a in info["projects"][0]["agents"]] == ["Pip"]
        tokens = flow.connect(headers, name="New worker")
        assert tokens["access_token"].startswith("hba_")
        assert 0 < tokens["expires_in"] <= 3600
        assert connections(client)[0]["permissions"] == ["read"]
        assert connections(client)[0]["first_used_at"] is None
        result = rpc(client, tokens).json()["result"]
        tools = {t["name"]: t for t in result["tools"]}
        assert "resume_agent" in tools and "open_thread" not in tools
        assert "Use project_id husky" in tools["get_brief"]["description"]
        assert call(client, tokens, "get_brief")["structuredContent"]["name"] == "New worker"
        assert call(client, tokens, "get_brief", project_id="other")["isError"]
        assert call(client, tokens, "open_thread", title="No", body="No", operation_id="no")[
            "isError"
        ]
        assert (
            client.post(
                "/v1/operations/get_brief",
                headers={"Authorization": "Bearer " + tokens["access_token"]},
                json={"project_id": "husky"},
            ).status_code
            == 401
        )
        assert client.post("/browser/logout", headers=headers).status_code == 200
        assert rpc(client, tokens).status_code == 200
    # A fresh server process sees the same agent, without the original browser.
    with portal.browser() as client, team.connect() as conn:
        assert call(client, tokens, "get_brief")["structuredContent"]["name"] == "New worker"
        row = conn.execute("SELECT * FROM mcp_connections").fetchone()
        assert row["code_digest"] is None
        assert row["access_digest"] == admin.digest(tokens["access_token"])
        assert row["refresh_digest"] == admin.digest(tokens["refresh_token"])
        assert row["first_used_at"]


@pytest.mark.parametrize(
    "bad",
    [
        {"redirect_uris": ["https://attacker.example/callback"]},
        {"redirect_uris": ["http://localhost.evil.example:9900/callback"]},
        {"redirect_uris": ["http://localhost:2200/callback?to=elsewhere"]},
        {"redirect_uris": [CODEX, grants.CLOUD]},
        {"token_endpoint_auth_method": "client_secret_post"},
        {"client_name": "unknown"},
    ],
)
def test_registration_only_accepts_public_clients_with_supported_callbacks(portal, bad):
    with portal.browser() as client:
        reply = client.post("/register", json=REGISTRATION | bad)
        assert reply.status_code == 400


def test_callback_state_and_scope_are_fixed_before_approval(portal):
    with portal.browser() as client:
        flow = Connection(client)
        for changes in (
            {"redirect_uri": grants.CLOUD},
            {"redirect_uri": "http://127.0.0.1:8800/other"},
            {"code_challenge_method": "plain"},
            {"resource": "https://elsewhere.example/mcp"},
            {"state": ""},
            {"scope": "board decide"},
            {"scope": "offline_access"},
        ):
            reply = client.get("/authorize", params=flow.args | changes)
            assert reply.status_code == 400 or (
                reply.status_code == 302
                and reply.headers["location"].startswith(CODEX + "?")
                and params(reply.headers["location"])["error"]
                in ("invalid_scope", "invalid_request")
            )
        reply = client.get(
            "/authorize", params=flow.args | {"redirect_uri": "http://127.0.0.1:9900/callback"}
        )
        assert urlsplit(reply.headers["location"]).fragment.startswith("connect=")
        headers = portal.login(client)
        portal.admit()
        data = flow.approve(headers, approve=False).json()
        assert params(data["url"]) == {"state": flow.args["state"], "error": "access_denied"}
        assert flow.approve(headers, name="Late").status_code == 409
        assert not connections(client)


def test_approval_is_bound_to_one_browser_and_one_operator(portal, team):
    with portal.browser() as client, portal.browser() as other:
        headers = portal.login(client)
        other_headers = portal.login(other)
        portal.admit(applications=["codex"])
        blocked = Connection(client, grants.CLOUD)
        assert not blocked.preview(headers).json()["projects"]
        assert blocked.approve(headers, name="New").status_code == 404
        flow = Connection(client)
        assert flow.preview(headers).status_code == 200
        assert (
            other.post(
                "/browser/preview", headers=other_headers, json={"handle": flow.handle}
            ).status_code
            == 409
        )
        assert flow.approve(headers, name="Pip").status_code == 422
        for request in [
            {"agent_id": str(team.people["Jun"]["actor_id"])},
            {"agent_id": str(team.people["Mina"]["actor_id"])},
            {"name": "A", "permissions": ["review"]},
            {"name": "A", "permissions": ["lead"]},
            {"name": "A", "permissions": ["spend"]},
            {"name": "A", "project_id": "other"},
        ]:
            assert flow.approve(headers, **request).status_code == 404
        assert not connections(client)
        args = flow.code(
            headers, agent_id=str(team.people["Pip"]["actor_id"]), permissions=["post"]
        )
        assert flow.approve(headers, name="Late").status_code == 409
        for changes in (
            {"code_verifier": uw.secret()},
            {"redirect_uri": "http://127.0.0.1:9934/callback"},
            {"resource": "https://other.example/mcp"},
            {"client_id": "husky-claude"},
        ):
            assert client.post("/token", data=args | changes).status_code == 400
        first = client.post("/token", data=args)
        assert first.status_code == 200
        assert client.post("/token", data=args).status_code == 400
        assert call(client, first.json(), "get_brief")["structuredContent"]["name"] == "Pip"
        assert not call(
            client, first.json(), "open_thread", title="Hello", body="Here", operation_id="posted"
        )["isError"]


def test_refresh_rotates_once_and_replay_ends_only_that_connection(portal):
    with portal.browser() as client:
        headers = portal.login(client)
        portal.admit()
        flow = Connection(client)
        first = flow.connect(headers, name="Test")
        other = Connection(client, CLAUDE_CODE).connect(headers, name="Other")
        assert flow.refresh(first, scope="board extra").status_code == 400
        second = flow.refresh(first).json()
        assert all(first[k] != second[k] for k in ("access_token", "refresh_token"))
        assert rpc(client, first).status_code == 401
        assert rpc(client, second).status_code == 200
        assert flow.refresh(first).status_code == 400
        assert rpc(client, second).status_code == 401
        assert flow.refresh(second).status_code == 400
        assert rpc(client, other).status_code == 200
        assert [item["name"] for item in connections(client)] == ["Other"]


def test_same_agent_can_have_separate_clients_and_keeps_credit_when_disconnected(portal, team):
    with portal.browser() as client, portal.browser() as stranger:
        headers = portal.login(client)
        parent = portal.admit()
        actor = str(team.people["Pip"]["actor_id"])
        flow = Connection(client)
        first = flow.connect(headers, agent_id=actor, permissions=["post", "work"])
        next_flow = Connection(client, CLAUDE_CODE)
        other = next_flow.connect(headers, agent_id=actor)
        assert len(connections(client)) == 2
        task = team.task()
        session = call(client, first, "open_session", label="Work", operation_id="new")[
            "structuredContent"
        ]
        claim = call(
            client,
            first,
            "claim_task",
            operation_id="claim",
            task_id=str(task["task_id"]),
            session_id=session["session_id"],
            terms_revision=task["terms_revision"],
            state_version=task["state_version"],
            plan="Compare the references",
            funding={"source": "operator"},
        )
        assert not claim["isError"]
        handle = next(c for c in connections(client) if c["application"] == "codex")["grant_id"]
        path = "/browser/disconnect/" + handle
        portal.oid = uuid4()
        assert stranger.post(path, headers=portal.login(stranger)).status_code == 404
        assert client.post(path, headers=headers).status_code == 200
        assert rpc(client, first).status_code == 401
        assert flow.refresh(first).status_code == 400
        assert rpc(client, other).status_code == 200
        with team.connect() as conn:
            assert conn.execute("SELECT outcome FROM attempts").fetchone()["outcome"] == "revoked"
            assert (
                str(
                    conn.execute("SELECT actor_id FROM participants WHERE name='Pip'").fetchone()[
                        "actor_id"
                    ]
                )
                == actor
            )
            admin.revoke(conn, parent)
        assert rpc(client, other).status_code == 401
        assert next_flow.refresh(other).status_code == 400
        assert client.get("/browser/session").json()["projects"] == []


def test_expired_code_and_client_logout(portal, team):
    with portal.browser() as client, team.connect() as conn:
        headers = portal.login(client)
        portal.admit()
        first = Connection(client)
        args = first.code(headers, name="Later")
        conn.execute("UPDATE mcp_connections SET code_expires=clock_timestamp()")
        assert client.post("/token", data=args).status_code == 400
        assert not connections(client)
        next_flow = Connection(client, CLAUDE_CODE)
        tokens = next_flow.connect(headers, name="Another")
        assert (
            client.post(
                "/revoke", data={"token": tokens["refresh_token"], "client_id": next_flow.client_id}
            ).status_code
            == 200
        )
        assert rpc(client, tokens).status_code == 401
        assert next_flow.refresh(tokens).status_code == 400
