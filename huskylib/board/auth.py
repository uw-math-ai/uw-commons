"""Map a bearer credential to a pre-approved client grant."""

import os
import re
from datetime import UTC, datetime
from urllib.parse import urlparse

import jwt

from .admin import PERMISSIONS, SERVICE_PERMISSIONS, digest
from .core import Credential, unauthenticated


def portal_origin(origin):
    # This address appears in invitation links and copyable shell commands.
    if not re.fullmatch(r"https?://[a-z0-9][a-z0-9.-]*(?::[0-9]{1,5})?", origin):
        raise ValueError("Set BOARD_ORIGIN to a lowercase board address without a trailing slash.")
    location = urlparse(origin)
    if location.port == 0 or (
        location.scheme == "http" and location.hostname not in {"localhost", "127.0.0.1"}
    ):
        raise ValueError("Use HTTPS for a shared board or HTTP on loopback.")
    if (location.scheme, location.port) in {("http", 80), ("https", 443)}:
        raise ValueError("Omit the default port from BOARD_ORIGIN.")
    return origin


class Auth:
    def __init__(
        self, origin: str, issuer: str | None = None, jwks_url: str | None = None, *, portal=None
    ):
        location = urlparse(origin)
        local = location.hostname in {"localhost", "127.0.0.1", "::1"}
        if (
            not location.hostname
            or location.username
            or location.password
            or location.path
            or location.query
            or location.fragment
            or location.scheme not in ("http", "https")
        ):
            raise ValueError("Set the board origin to the scheme, host and optional port.")
        if not local and (not (issuer or portal) or location.scheme != "https"):
            raise ValueError("A non-local board needs HTTPS and a configured identity provider.")
        if portal:
            portal_origin(origin)
            if portal.demo and (not local or location.scheme != "http"):
                raise ValueError("The demonstration runs only on loopback.")
        self.local = local
        self.portal = portal
        self.origin = origin
        self.host = location.netloc
        self.resource = f"{origin}/mcp"
        self.issuer = issuer
        self.jwks = None
        if issuer or jwks_url:
            if (
                not issuer
                or not issuer.startswith("https://")
                or not jwks_url
                or not jwks_url.startswith("https://")
            ):
                raise ValueError("Enter the HTTPS addresses of the issuer and its signing keys.")
            self.jwks = jwt.PyJWKClient(jwks_url, timeout=5)

    @classmethod
    def from_env(cls):
        from .access.uw import NetID

        origin = os.getenv("BOARD_ORIGIN", "http://127.0.0.1:8000")
        portal = NetID.from_env(origin)
        return cls(
            origin,
            os.getenv("BOARD_ISSUER"),
            os.getenv("BOARD_JWKS_URL"),
            portal=portal,
        )

    @property
    def challenge(self):
        if self.issuer or self.portal:
            return (
                f'Bearer resource_metadata="{self.origin}/.well-known/oauth-protected-resource/mcp"'
            )
        return "Bearer"

    def metadata(self):
        return {
            "resource": self.resource,
            "authorization_servers": [self.origin if self.portal else self.issuer],
            "bearer_methods_supported": ["header"],
            "scopes_supported": ["board"]
            if self.portal
            else sorted(set.union(*PERMISSIONS.values()) | SERVICE_PERMISSIONS),
        }

    def verify(self, header: str, *, mcp=False):
        scheme, _, token = header.partition(" ")
        if scheme.lower() != "bearer" or not token or len(token) > 16384 or " " in token:
            raise unauthenticated()
        if self.portal and mcp and token.startswith("hba_"):
            return Credential(access_digest=digest(token), resource=self.resource)
        if self.jwks is None:
            if self.portal:
                raise unauthenticated()
            # Opaque tokens are accepted only for the loopback rehearsal.
            return Credential(digest=digest(token))
        try:
            key = self.jwks.get_signing_key_from_jwt(token)
            claims = jwt.decode(
                token,
                key.key,
                algorithms=["RS256", "ES256"],
                issuer=self.issuer,
                audience=self.resource,
                options={"require": ["iss", "aud", "exp", "iat", "sub", "client_id", "scope"]},
            )
            if not all(
                isinstance(claims[k], str) and claims[k] for k in ("sub", "client_id", "scope")
            ):
                raise unauthenticated()
            return Credential(
                issuer=self.issuer,
                subject=claims["sub"],
                client=claims["client_id"],
                expiry=datetime.fromtimestamp(claims["exp"], UTC),
                scopes=frozenset(claims["scope"].split()),
            )
        except (jwt.PyJWTError, TypeError, ValueError, OverflowError, OSError):
            raise unauthenticated() from None
