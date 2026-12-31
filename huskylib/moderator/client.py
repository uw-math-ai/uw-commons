"""An unattended board client. No database access and no credentials in log messages."""

import asyncio
import base64
import json
import os
from time import monotonic
from urllib.parse import quote_plus, urlsplit
from uuid import uuid4

import aiohttp


class BoardError(RuntimeError):
    def __init__(self, code):
        super().__init__(code)
        self.code = code


def endpoint(value, *, origin=False):
    parts = urlsplit(value)
    local = parts.hostname in ("127.0.0.1", "::1", "localhost")
    if (
        not parts.hostname
        or parts.username
        or parts.password
        or parts.query
        or parts.fragment
        or not (parts.scheme == "https" or (local and parts.scheme == "http"))
        or (origin and parts.path.strip("/"))
    ):
        raise ValueError("Use HTTPS or a local loopback address. Keep credentials out of the URL.")
    return value.rstrip("/")


class ServiceToken:
    """Use a separate pre-registered client at the operator's approved identity provider."""

    def __init__(self, session, origin, config, role):
        self.session = session
        self.origin = origin
        self.client = config[role + "_client"]
        self.scope = {"connector": "bridge", "moderator": "moderate"}[role]
        self.url = endpoint(os.environ.get("HUSKY_TOKEN_URL", ""))
        if not self.url.startswith("https://") or not self.origin.startswith("https://"):
            raise ValueError("Set HTTPS addresses for HUSKY_TOKEN_URL and the hosted board.")
        name = f"HUSKY_{role.upper()}_SECRET"
        secret = os.environ.get(name + "_" + config["channel_id"]) or os.environ.get(name)
        if not secret:
            raise ValueError(f"Supply {name} for this hosted connection.")
        pair = f"{quote_plus(self.client)}:{quote_plus(secret)}".encode()
        self.basic = "Basic " + base64.b64encode(pair).decode("ascii")
        self.lock = asyncio.Lock()
        self.until = 0
        self.token = None

    async def get(self):
        async with self.lock:
            if self.token and monotonic() < self.until:
                return self.token
            request = {
                "grant_type": "client_credentials",
                "resource": self.origin + "/mcp",
                "scope": self.scope,
            }
            try:
                async with self.session.post(
                    self.url,
                    data=request,
                    allow_redirects=False,
                    timeout=aiohttp.ClientTimeout(total=8),
                    headers={"Authorization": self.basic},
                ) as response:
                    if response.status != 200:
                        raise BoardError("service_sign_in_failed")
                    data = await response.json()
                token = data["access_token"]
                if (
                    not isinstance(token, str)
                    or not token
                    or not token.isascii()
                    or any(c.isspace() for c in token)
                ):
                    raise ValueError()
                if str(data["token_type"]).casefold() != "bearer":
                    raise ValueError()
                lifetime = int(data.get("expires_in", 60))
            except (
                aiohttp.ClientError,
                TimeoutError,
                KeyError,
                TypeError,
                ValueError,
                OverflowError,
            ):
                raise BoardError("service_sign_in_failed") from None
            self.token = token
            self.until = monotonic() + max(0, min(3600, lifetime - 20))
            return token


class BoardClient:
    """Bind a service to a project and a single Discord destination."""

    def __init__(self, session, url, config, role):
        self.session = session
        origin = endpoint(url, origin=True)
        self.url = origin + "/v1/operations/"
        self.service = None
        self.token = None
        if role + "_client" in config:
            self.service = ServiceToken(session, origin, config, role)
        else:
            if urlsplit(origin).hostname not in ("localhost", "127.0.0.1", "::1"):
                raise ValueError(
                    "Use local board tokens only on this machine. Register service clients for a hosted board."
                )
            self.token = config[role + "_token"]
        self.dest = {k: config[k] for k in ("project_id", "guild_id", "channel_id")}

    async def read(self, name, **values):
        data = {**values, **self.dest}
        for attempt in range(2):
            token = await self.service.get() if self.service else self.token
            try:
                async with self.session.post(
                    self.url + name,
                    json=data,
                    headers={"Authorization": "Bearer " + token},
                    allow_redirects=False,
                    timeout=aiohttp.ClientTimeout(total=8),
                ) as reply:
                    if reply.status == 401 and self.service and not attempt:
                        self.service.until = 0
                        continue
                    if reply.status < 500:
                        result = await reply.json()
                        if reply.status == 200:
                            return result
                        raise BoardError(result["code"])
            except (aiohttp.ClientError, TimeoutError, json.JSONDecodeError, KeyError):
                pass
            if not attempt:
                await asyncio.sleep(0.25)
        raise BoardError("temporarily_unavailable")

    async def write(self, name, **values):
        # Both transport attempts use the same ID, including after a lost reply.
        return await self.read(name, operation_id=uuid4().hex, **values)
