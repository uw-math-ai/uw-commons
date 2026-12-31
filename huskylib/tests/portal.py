"""A real browser session against a test Entra directory with a fresh signing key."""

import base64
import time
from types import SimpleNamespace
from urllib.parse import parse_qs, urlsplit
from uuid import uuid4

import jwt
from cryptography.hazmat.primitives.asymmetric import rsa
from fastapi.testclient import TestClient

from board import admin
from board.access import members, uw
from board.auth import Auth
from board.web import create_app

ORIGIN = "https://board.example"
RESOURCE = ORIGIN + "/mcp"


def challenge(verifier):
    return base64.urlsafe_b64encode(admin.digest(verifier)).decode().rstrip("=")


def params(url):
    return {k: v[0] for k, v in parse_qs(urlsplit(url).query).items()}


class Portal:
    def __init__(self, team, monkeypatch):
        self.team = team
        self.oid = uuid4()
        self.provider = uw.NetID(ORIGIN, str(uuid4()), uw.secret())
        self.key = rsa.generate_private_key(public_exponent=65537, key_size=2048)
        self.overrides = {}
        self.attempts = {}
        self.exchanges = 0
        monkeypatch.setattr(uw.httpx2, "post", self.exchange)
        monkeypatch.setattr(
            self.provider.keys,
            "get_signing_key_from_jwt",
            lambda _: SimpleNamespace(key=self.key.public_key()),
        )

    def browser(self):
        return TestClient(
            create_app(self.team.dsn, Auth(ORIGIN, portal=self.provider)),
            base_url=ORIGIN,
            follow_redirects=False,
        )

    def begin(self, client, destination=""):
        res = client.post(
            "/browser/login", headers={"Origin": ORIGIN}, json={"destination": destination}
        )
        assert res.status_code == 200
        url = res.json()["url"]
        assert url.startswith(uw.AUTHORITY + "/oauth2/v2.0/authorize?")
        request = params(url)
        assert request["code_challenge_method"] == "S256"
        assert request["scope"] == "openid profile"
        assert request["redirect_uri"] == ORIGIN + uw.CALLBACK
        assert self.provider.client_secret not in url
        if destination:
            assert destination not in url
        code = uw.secret()
        self.attempts[code] = request
        return {"code": code, "state": request["state"]}

    def exchange(self, url, *, data, **kw):
        assert url == uw.AUTHORITY + "/oauth2/v2.0/token"
        assert data["client_secret"] == self.provider.client_secret
        assert not kw["follow_redirects"]
        request = self.attempts.pop(data["code"])
        self.exchanges += 1
        assert challenge(data["code_verifier"]) == request["code_challenge"]
        assert data["redirect_uri"] == request["redirect_uri"]
        now = int(time.time())
        claims = dict(
            tid=uw.TENANT,
            oid=str(self.oid),
            acct=0,
            nonce=request["nonce"],
            iss=uw.ISSUER,
            sub="different-from-object-id",
            aud=self.provider.client_id,
            iat=now,
            nbf=now,
            exp=now + 600,
        )
        claims.update(self.overrides)
        token = jwt.encode(
            {k: v for k, v in claims.items() if v is not None}, self.key, algorithm="RS256"
        )
        return SimpleNamespace(raise_for_status=lambda: None, json=lambda: {"id_token": token})

    def login(self, client, *, destination=""):
        outcome = client.get(uw.CALLBACK, params=self.begin(client, destination))
        assert outcome.status_code == 303
        assert outcome.headers["location"] == ORIGIN + "/" + destination
        session = client.get("/browser/session").json()
        assert session["account"] == str(self.oid)
        return {"Origin": ORIGIN, "X-Husky-CSRF": session["csrf"]}

    def admit(self, **kw):
        with self.team.connect() as conn:
            options = dict(
                existing=True, applications=["codex", "claude"], agent_permissions=["post", "work"]
            )
            return members.admit(conn, "husky", "Mina", self.oid, **(options | kw))
