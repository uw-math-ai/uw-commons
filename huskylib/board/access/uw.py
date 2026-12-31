"""UW is the only upstream authority. Neither client tokens nor UW claims are board grants."""

import base64
import hashlib
import hmac
import os
import re
import secrets
import time
from dataclasses import dataclass
from datetime import UTC, datetime
from pathlib import Path
from urllib.parse import urlencode
from uuid import UUID, uuid4

import httpx2
import jwt
from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric.rsa import RSAPrivateKey
from starlette.responses import JSONResponse, RedirectResponse

from ..admin import digest
from ..core import Error, invalid, unauthenticated

# UW-IT, Entra ID Application Integration Guide, KB0034849.
TENANT = "f6b6dd5b-f02f-441a-99a0-162ac5060bd2"
AUTHORITY = f"https://login.microsoftonline.com/{TENANT}"
TOKEN_ENDPOINT = AUTHORITY + "/oauth2/v2.0/token"
ISSUER = AUTHORITY + "/v2.0"
CALLBACK = "/auth/uw/callback"
HANDLE = re.compile(r"[A-Za-z0-9_-]{43}")
DESTINATION = re.compile(
    r"(?:#(?:join|connect)=[A-Za-z0-9_-]{43}|(?:[?]project=[a-zA-Z0-9._:-]{1,100})?(?:#thread=[a-f0-9-]{36})?)"
)


def secret():
    return secrets.token_urlsafe(32)


class AppCertificate:
    """Microsoft Entra private_key_jwt for a shared board."""

    def __init__(self, certificate, key):
        self.cert = x509.load_pem_x509_certificate(Path(certificate).read_bytes())
        self.key = serialization.load_pem_private_key(Path(key).read_bytes(), password=None)
        if (
            not isinstance(self.key, RSAPrivateKey)
            or self.key.key_size < 2048
            or self.key.public_key() != self.cert.public_key()
        ):
            raise ValueError("Use the matching RSA key and certificate for this application.")
        if not self.cert.not_valid_before_utc <= datetime.now(UTC) < self.cert.not_valid_after_utc:
            raise ValueError("The UW application certificate is outside its validity period.")
        self.fingerprint = (
            base64.urlsafe_b64encode(self.cert.fingerprint(hashes.SHA256())).decode().rstrip("=")
        )

    def assertion(self, client_id):
        now = int(time.time())
        return jwt.encode(
            {
                "aud": TOKEN_ENDPOINT,
                "iss": client_id,
                "sub": client_id,
                "jti": str(uuid4()),
                "nbf": now,
                "iat": now,
                "exp": now + 300,
            },
            self.key,
            algorithm="PS256",
            headers={"x5t#S256": self.fingerprint},
        )


class NetID:
    demo = False

    def __init__(self, origin, client_id, client_secret=None, *, certificate=None):
        if not client_id or bool(client_secret) == bool(certificate):
            raise ValueError(
                "Set UW_CLIENT_ID and either a certificate and key or UW_CLIENT_SECRET."
            )
        if client_secret and client_secret != client_secret.strip():
            raise ValueError("Remove the surrounding spaces from UW_CLIENT_SECRET.")
        try:
            self.client_id = str(UUID(client_id))
        except ValueError:
            raise ValueError("Use the application (client) ID from UW Entra.") from None
        self.client_secret = client_secret
        self.certificate = certificate
        self.callback = origin + CALLBACK
        self.keys = jwt.PyJWKClient(AUTHORITY + "/discovery/v2.0/keys", timeout=6)

    @classmethod
    def from_env(cls, origin):
        names = ("UW_CLIENT_ID", "UW_CLIENT_SECRET", "UW_CERTIFICATE_PATH", "UW_PRIVATE_KEY_PATH")
        if not any(k in os.environ for k in names):
            return None
        client, key, cert_path, key_path = (os.getenv(k) for k in names)
        certificate = None
        if cert_path is not None or key_path is not None:
            if not (cert_path and key_path):
                raise ValueError("Set both UW_CERTIFICATE_PATH and UW_PRIVATE_KEY_PATH.")
            certificate = AppCertificate(cert_path, key_path)
        return cls(origin, client, key, certificate=certificate)

    def credentials(self):
        if self.certificate:
            return {
                "client_assertion_type": "urn:ietf:params:oauth:client-assertion-type:jwt-bearer",
                "client_assertion": self.certificate.assertion(self.client_id),
            }
        return {"client_secret": self.client_secret}

    def authorize(self, state, nonce, verifier):
        challenge = base64.urlsafe_b64encode(digest(verifier)).decode().rstrip("=")
        return (
            AUTHORITY
            + "/oauth2/v2.0/authorize?"
            + urlencode(
                {
                    "client_id": self.client_id,
                    "redirect_uri": self.callback,
                    "scope": "openid profile",
                    "response_type": "code",
                    "response_mode": "query",
                    "state": state,
                    "nonce": nonce,
                    "code_challenge": challenge,
                    "code_challenge_method": "S256",
                }
            )
        )

    def redeem(self, code, nonce, verifier):
        try:
            response = httpx2.post(
                TOKEN_ENDPOINT,
                data={
                    "client_id": self.client_id,
                    **self.credentials(),
                    "code": code,
                    "code_verifier": verifier,
                    "redirect_uri": self.callback,
                    "grant_type": "authorization_code",
                    "scope": "openid profile",
                },
                timeout=10,
                follow_redirects=False,
                trust_env=False,
            )
            response.raise_for_status()
            raw = response.json()["id_token"]
            if not isinstance(raw, str) or len(raw) > 32768:
                raise ValueError()
            key = self.keys.get_signing_key_from_jwt(raw)
            claims = jwt.decode(
                raw,
                key.key,
                algorithms=["RS256"],
                audience=self.client_id,
                issuer=ISSUER,
                options={
                    "strict_aud": True,
                    "require": ["exp", "iat", "nbf", "tid", "oid", "sub", "nonce", "iss", "aud"],
                },
            )
            if (
                claims["tid"] != TENANT
                or not hmac.compare_digest(nonce, claims["nonce"])
                or claims.get("azp", self.client_id) != self.client_id
            ):
                raise ValueError()
            # Entra also admits invited guests to a single tenant. Ask for the
            # optional acct ID-token claim so that a guest cannot enroll.
            if "acct" not in claims:
                raise Error(
                    "missing_account_type",
                    "Ask the administrator to add the acct claim to UW ID tokens.",
                    403,
                )
            if str(claims["acct"]) != "0":
                raise Error(
                    "not_uw_member",
                    "Sign in with a UW member account. A guest account cannot open this board.",
                    403,
                )
            return UUID(str(claims["oid"]))
        except (
            jwt.PyJWTError,
            ValueError,
            TypeError,
            KeyError,
            OverflowError,
            OSError,
            httpx2.HTTPError,
        ):
            raise Error(
                "sign_in_failed", "UW sign-in could not be verified. Start again.", 401
            ) from None


@dataclass(frozen=True)
class Browser:
    digest: bytes
    oid: UUID
    csrf: str


class Sessions:
    def __init__(self, board):
        self.pool = board.pool
        self.origin = board.auth.origin
        self.provider = board.auth.portal
        self.secure = self.origin.startswith("https://")
        prefix = "__Host-" if self.secure else ""
        self.cookie = prefix + "husky-session"
        self.login_cookie = prefix + "husky-login"

    def set_cookie(self, response, key, value, lifetime):
        response.set_cookie(
            key,
            value,
            httponly=True,
            secure=self.secure,
            samesite="lax",
            path="/",
            max_age=lifetime,
        )

    def same_origin(self, request):
        if request.headers.getlist("origin") != [self.origin]:
            raise Error("forbidden", "Open the board in your browser and try again.", 403)

    def current(self, request, *, optional=False):
        value = request.cookies.get(self.cookie, "")
        row = None
        if HANDLE.fullmatch(value):
            with self.pool.connection() as conn:
                row = conn.execute(
                    """SELECT object_id FROM browser_sessions
                    WHERE digest=%s AND origin=%s AND expires_at>clock_timestamp()""",
                    (digest(value), self.origin),
                ).fetchone()
        if not row:
            if optional:
                return None
            raise unauthenticated()
        csrf = hashlib.sha256(("husky-csrf-" + value).encode()).hexdigest()
        if request.method == "POST":
            self.same_origin(request)
            if request.headers.getlist("x-husky-csrf") != [csrf]:
                raise Error("forbidden", "Refresh the page to continue.", 403)
        return Browser(digest(value), row["object_id"], csrf)

    def begin(self, request, destination):
        self.same_origin(request)
        if not DESTINATION.fullmatch(destination):
            raise invalid("Open the project or invitation again.")
        state, nonce, verifier = secret(), secret(), secret()
        # Keep the invitation out of PostgreSQL, OAuth state and the UW redirect.
        suffix = base64.urlsafe_b64encode(destination.encode()).decode().rstrip("=")
        cookie = secret() + "." + suffix
        with self.pool.connection() as conn, conn.transaction():
            conn.execute("DELETE FROM uw_logins WHERE expires_at<=clock_timestamp()")
            conn.execute("DELETE FROM browser_sessions WHERE expires_at<=clock_timestamp()")
            conn.execute(
                """INSERT INTO uw_logins(state_digest,cookie_digest,nonce,verifier)
                VALUES(%s,%s,%s,%s)""",
                (digest(state), digest(cookie), nonce, verifier),
            )
        response = JSONResponse({"url": self.provider.authorize(state, nonce, verifier)})
        self.set_cookie(response, self.login_cookie, cookie, 600)
        return response

    def finish(self, request):
        q = request.query_params
        cookie = request.cookies.get(self.login_cookie, "")
        if len(q.getlist("state")) != 1 or not HANDLE.fullmatch(q["state"]) or "." not in cookie:
            raise unauthenticated()
        # Consume the attempt before contacting Microsoft. No connection or transaction
        # stays open across that network call.
        with self.pool.connection() as conn:
            flow = conn.execute(
                """DELETE FROM uw_logins WHERE state_digest=%s AND cookie_digest=%s
                AND expires_at>clock_timestamp() RETURNING nonce,verifier""",
                (digest(q["state"]), digest(cookie)),
            ).fetchone()
        if not flow or len(q.getlist("code")) != 1 or not q["code"] or "error" in q:
            raise unauthenticated()
        oid = self.provider.redeem(q["code"], flow["nonce"], flow["verifier"])
        destination = base64.urlsafe_b64decode(cookie.split(".", 1)[1] + "==").decode()
        session = secret()
        with self.pool.connection() as conn, conn.transaction():
            conn.execute("INSERT INTO uw_accounts VALUES (%s) ON CONFLICT DO NOTHING", (oid,))
            conn.execute(
                "DELETE FROM browser_sessions WHERE digest=%s",
                (digest(request.cookies.get(self.cookie, "")),),
            )
            conn.execute(
                "INSERT INTO browser_sessions(digest,object_id,origin) VALUES (%s,%s,%s)",
                (digest(session), oid, self.origin),
            )
        response = RedirectResponse(self.origin + "/" + destination, status_code=303)
        self.set_cookie(response, self.cookie, session, 8 * 3600)
        self.set_cookie(response, self.login_cookie, "", 0)
        return response

    def logout(self, request):
        session = self.current(request)
        with self.pool.connection() as conn:
            conn.execute("DELETE FROM browser_sessions WHERE digest=%s", (session.digest,))
        response = JSONResponse({"signed_out": True})
        self.set_cookie(response, self.cookie, "", 0)
        self.set_cookie(response, self.login_cookie, "", 0)
        return response
