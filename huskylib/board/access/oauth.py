"""A narrow OAuth authorization server for the board, built on the MCP SDK.

The board issues only project credentials. Upstream UW tokens are never forwarded.
The client label on a loopback login is a claim, not proof of the executable's identity.
"""

import re
from urllib.parse import urlsplit

from mcp.server.auth.handlers.authorize import AuthorizationHandler
from mcp.server.auth.handlers.register import RegistrationHandler
from mcp.server.auth.handlers.revoke import RevocationHandler
from mcp.server.auth.handlers.token import TokenHandler
from mcp.server.auth.middleware.client_auth import ClientAuthenticator
from mcp.server.auth.provider import (
    AccessToken,
    AuthorizationCode,
    AuthorizeError,
    RefreshToken,
    RegistrationError,
    TokenError,
)
from mcp.server.auth.settings import ClientRegistrationOptions
from mcp.shared.auth import InvalidRedirectUriError, OAuthClientInformationFull, OAuthToken
from psycopg.types.json import Jsonb
from starlette.concurrency import run_in_threadpool
from starlette.responses import JSONResponse
from starlette.routing import Route

from .. import admin
from . import grants
from .uw import HANDLE, secret

# Public clients use PKCE. The scope selects the service, with the narrower
# project, actor and allowed actions confirmed separately on every installation.
SCOPES = ["board", "offline_access"]
LOOPBACK = re.compile(
    r"http://(127[.]0[.]0[.]1|localhost):[1-9][0-9]{0,4}/callback(?:/[a-zA-Z0-9_-]{1,128})?"
)


class Client(OAuthClientInformationFull):
    application: str

    def validate_redirect_uri(self, redirect_uri):
        if not redirect_uri:
            raise InvalidRedirectUriError("Include the callback for this connection.")
        original = str(self.redirect_uris[0])
        target = str(redirect_uri)
        # RFC 8252 section 7.3 allows native clients to choose a fresh port.
        if LOOPBACK.fullmatch(original) and LOOPBACK.fullmatch(target):
            a, b = urlsplit(original), urlsplit(target)
            if (a.hostname, a.path) == (b.hostname, b.path):
                return redirect_uri
        return super().validate_redirect_uri(redirect_uri)


def registration(info):
    if info.token_endpoint_auth_method != "none" or set(info.grant_types) != {
        "authorization_code",
        "refresh_token",
    }:
        raise RegistrationError(
            "invalid_client_metadata", "Use a public client with authorization code and refresh."
        )
    if not info.redirect_uris or len(info.redirect_uris) != 1:
        raise RegistrationError("invalid_redirect_uri", "Register a single supported callback.")
    uri = str(info.redirect_uris[0])
    name = (info.client_name or "").casefold()
    if uri == grants.CLOUD:
        app = "claude"
    elif LOOPBACK.fullmatch(uri) and (name == "codex" or name.startswith("claude code")):
        app = "codex" if name == "codex" else "claude-code"
    else:
        raise RegistrationError(
            "invalid_redirect_uri", "Use Codex, Claude Code or the Claude connector."
        )
    return app, uri


def register(conn, origin, client_id, app, uri):
    conn.execute(
        """DELETE FROM mcp_clients m WHERE m.created_at < clock_timestamp()-interval '7 days'
           AND NOT EXISTS (SELECT FROM mcp_connections c WHERE c.client_id=m.client_id)
           AND NOT EXISTS (SELECT FROM mcp_requests r WHERE r.client_id=m.client_id
                           AND r.expires_at>clock_timestamp())"""
    )
    conn.execute(
        """INSERT INTO mcp_clients(client_id,origin,application,redirect_uri)
        VALUES(%s,%s,%s,%s)""",
        (client_id, origin, app, uri),
    )


def client_info(conn, origin, client_id):
    if client_id == "husky-claude":
        # Choose "Your own OAuth client" on claude.ai. This is a public ID.
        app, uri = "claude", grants.CLOUD
    elif client_id == "husky-claude-code":
        # Native Claude Code picks a temporary port for this callback.
        app, uri = "claude-code", "http://localhost:8766/callback"
    else:
        row = conn.execute(
            """SELECT application,redirect_uri FROM mcp_clients
            WHERE client_id=%s AND origin=%s""",
            (client_id, origin),
        ).fetchone()
        if not row:
            return None
        app, uri = row["application"], row["redirect_uri"]
    return Client(
        application=app,
        client_id=client_id,
        client_name=grants.LABELS[app],
        redirect_uris=[uri],
        token_endpoint_auth_method="none",
        scope=" ".join(SCOPES),
        grant_types=["authorization_code", "refresh_token"],
    )


def request_params(resource, client, params):
    if params.resource is not None and params.resource != resource:
        raise AuthorizeError("invalid_target", "Use this server's MCP address.")
    if not params.state or len(params.state) > 2048 or not HANDLE.fullmatch(params.code_challenge):
        raise AuthorizeError("invalid_request", "Provide a state and an S256 challenge.")
    scopes = params.scopes or ["board"]
    if "board" not in scopes:
        raise AuthorizeError("invalid_scope", "Request access to the board.")
    return {
        "application": client.application,
        "redirect_uri": str(params.redirect_uri),
        "code_challenge": params.code_challenge,
        "state": params.state,
        "scopes": scopes,
    }


def request_access(conn, resource, client_id, saved):
    handle = secret()
    conn.execute("DELETE FROM mcp_requests WHERE expires_at<=clock_timestamp()")
    conn.execute(
        """INSERT INTO mcp_requests(digest,client_id,resource,params)
        VALUES(%s,%s,%s,%s)""",
        (admin.digest(handle), client_id, resource, Jsonb(saved)),
    )
    return handle


def code_details(conn, resource, client_id, code):
    row = conn.execute(
        """SELECT scopes,code_expires,challenge,redirect_uri FROM mcp_connections
           WHERE resource=%s AND client_id=%s AND code_digest=%s""",
        (resource, client_id, admin.digest(code)),
    ).fetchone()
    if row:
        return AuthorizationCode(
            code=code,
            scopes=row["scopes"],
            expires_at=row["code_expires"].timestamp(),
            client_id=client_id,
            code_challenge=row["challenge"],
            redirect_uri=row["redirect_uri"],
            redirect_uri_provided_explicitly=True,
            resource=resource,
        )
    return None


def lookup(conn, resource, token, client_id=None):
    hashed = admin.digest(token)
    if client_id is None:
        row = conn.execute(
            """SELECT grant_id,client_id,scopes,access_expires AS expires_at
            FROM mcp_connections WHERE access_digest=%s AND resource=%s""",
            (hashed, resource),
        ).fetchone()
        model = AccessToken
    else:
        row = conn.execute(
            """SELECT c.grant_id,c.client_id,c.scopes,g.expires_at FROM mcp_connections c
            JOIN grants g USING(grant_id) WHERE c.resource=%s AND c.client_id=%s
            AND (c.refresh_digest=%s OR c.grant_id=(SELECT grant_id FROM mcp_rotations WHERE digest=%s))""",
            (resource, client_id, hashed, hashed),
        ).fetchone()
        model = RefreshToken
    if row:
        return model(
            token=token,
            client_id=row["client_id"],
            scopes=row["scopes"],
            resource=resource,
            subject=str(row["grant_id"]),
            expires_at=int(row["expires_at"].timestamp()),
        )
    return None


class Provider:
    def __init__(self, board):
        self.origin = board.auth.origin
        self.resource = board.auth.resource
        self.pool = board.pool

    async def db(self, action, *args, **kw):
        def run():
            with self.pool.connection() as conn:
                return action(conn, *args, **kw)

        return await run_in_threadpool(run)

    async def register_client(self, info):
        await self.db(register, self.origin, info.client_id, *registration(info))

    async def get_client(self, client_id):
        return await self.db(client_info, self.origin, client_id)

    async def authorize(self, client, params):
        saved = request_params(self.resource, client, params)
        handle = await self.db(request_access, self.resource, client.client_id, saved)
        return self.origin + "/#connect=" + handle

    async def load_authorization_code(self, client, code):
        return await self.db(code_details, self.resource, client.client_id, code)

    async def load_refresh_token(self, client, refresh_token):
        return await self.db(lookup, self.resource, refresh_token, client.client_id)

    async def load_access_token(self, token):
        return await self.db(lookup, self.resource, token)

    async def issue(self, client, token, refresh):
        result = await self.db(
            grants.exchange, client.client_id, self.resource, token, refresh=refresh
        )
        if not result:
            raise TokenError("invalid_grant", "This connection needs a new approval.")
        return OAuthToken(**result)

    async def exchange_authorization_code(self, client, authorization_code):
        return await self.issue(client, authorization_code.code, False)

    async def exchange_refresh_token(self, client, refresh_token, scopes):
        if set(scopes) != set(refresh_token.scopes):
            raise TokenError("invalid_scope", "Use the approved scopes.")
        return await self.issue(client, refresh_token.token, True)

    async def revoke_token(self, token):
        await self.db(admin.revoke, token.subject)


def install(app, board):
    provider = Provider(board)
    client_auth = ClientAuthenticator(provider)
    options = ClientRegistrationOptions(enabled=True, default_scopes=["board"], valid_scopes=SCOPES)
    handlers = {
        "/authorize": AuthorizationHandler(provider),
        "/token": TokenHandler(provider, client_auth),
        "/revoke": RevocationHandler(provider, client_auth),
        "/register": RegistrationHandler(provider, options),
    }
    origin = provider.origin

    @app.get("/.well-known/oauth-authorization-server", include_in_schema=False)
    def metadata():
        return {
            "issuer": origin,
            "authorization_endpoint": origin + "/authorize",
            "token_endpoint": origin + "/token",
            "registration_endpoint": origin + "/register",
            "revocation_endpoint": origin + "/revoke",
            "token_endpoint_auth_methods_supported": ["none"],
            "revocation_endpoint_auth_methods_supported": ["none"],
            "response_types_supported": ["code"],
            "grant_types_supported": ["authorization_code", "refresh_token"],
            "code_challenge_methods_supported": ["S256"],
            "scopes_supported": SCOPES,
        }

    async def handle(request):
        path = request.url.path
        bad = JSONResponse({"error": "invalid_request"}, 400)
        if path != "/register":
            if path == "/authorize":
                data = request.query_params
                if data.get("code_challenge_method") != "S256" or not data.get("redirect_uri"):
                    return bad
            else:
                if (
                    request.headers.get("content-type", "").split(";")[0].strip()
                    != "application/x-www-form-urlencoded"
                ):
                    return bad
                data = await request.form()
                if (
                    path == "/token"
                    and data.get("grant_type") == "authorization_code"
                    and not re.fullmatch(r"[a-zA-Z0-9._~-]{43,128}", data.get("code_verifier", ""))
                ):
                    return bad
            if len(data) != len(data.multi_items()) or any(
                chr(0) in value for value in data.values()
            ):
                return bad
            if "resource" in data and data["resource"] != provider.resource:
                return JSONResponse({"error": "invalid_target"}, 400)
        return await handlers[path].handle(request)

    for path in handlers:
        app.router.routes.append(
            Route(path, handle, methods=["GET" if path == "/authorize" else "POST"])
        )
