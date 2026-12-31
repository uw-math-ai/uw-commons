"""Check the boundary between directory membership and a project role."""

from datetime import UTC, datetime, timedelta
from uuid import uuid4

import pytest
from cryptography.hazmat.primitives.asymmetric import rsa

from board import admin
from board.access import members, uw
from board.auth import Auth
from examples.signin import Rehearsal

from .portal import ORIGIN, RESOURCE


def test_environment_requires_a_private_uw_application(monkeypatch):
    for name in ("BOARD_ISSUER", "BOARD_JWKS_URL", "UW_CLIENT_ID", "UW_CLIENT_SECRET"):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setenv("BOARD_ORIGIN", ORIGIN)
    with pytest.raises(ValueError):
        Auth.from_env()
    monkeypatch.setenv("UW_CLIENT_ID", str(uuid4()))
    with pytest.raises(ValueError):
        Auth.from_env()
    monkeypatch.setenv("UW_CLIENT_SECRET", "secret")
    assert Auth.from_env().portal.callback == ORIGIN + uw.CALLBACK
    with pytest.raises(ValueError):
        Auth(ORIGIN, portal=Rehearsal())
    for bad in (
        "http://board.example",
        ORIGIN + "/",
        ORIGIN + "#fragment",
        ORIGIN + ";command",
        ORIGIN + "/mcp",
    ):
        monkeypatch.setenv("BOARD_ORIGIN", bad)
        with pytest.raises(ValueError):
            Auth.from_env()


def test_login_requires_a_browser_state_and_only_allows_board_destinations(portal):
    with portal.browser() as first, portal.browser() as second:
        assert first.post("/browser/login", json={}).status_code == 403
        for url in (
            "//elsewhere.example",
            "https://elsewhere.example",
            "#join=bad",
            "?project=x&next=y",
        ):
            assert (
                first.post(
                    "/browser/login", headers={"Origin": ORIGIN}, json={"destination": url}
                ).status_code
                == 422
            )
        destination = "#join=" + uw.secret()
        query = portal.begin(first, destination)
        for client, attempt in [(second, query), (first, query | {"state": uw.secret()})]:
            res = client.get(uw.CALLBACK, params=attempt)
            assert res.headers["location"] == ORIGIN + "/#error=sign_in_failed"
        assert portal.exchanges == 0
        res = first.get(uw.CALLBACK, params=query)
        assert res.headers["location"] == ORIGIN + "/" + destination
        cookie = res.headers.get_list("set-cookie")[0]
        for flag in (
            "__Host-husky-session=",
            "Secure",
            "HttpOnly",
            "SameSite=lax",
            "Max-Age=28800",
            "Path=/",
        ):
            assert flag in cookie
        assert "Domain=" not in cookie
        assert "no-store" in res.headers["cache-control"]
        assert res.headers["referrer-policy"] == "no-referrer"
        assert first.get(uw.CALLBACK, params=query).headers["location"].endswith("sign_in_failed")
        assert portal.exchanges == 1
        assert not second.get("/browser/session").json()["signed_in"]


@pytest.mark.parametrize(
    ("overrides", "error"),
    [
        ({"tid": str(uuid4())}, "sign_in_failed"),
        ({"aud": str(uuid4())}, "sign_in_failed"),
        ({"iss": ORIGIN}, "sign_in_failed"),
        ({"azp": "someone-else"}, "sign_in_failed"),
        ({"exp": 10}, "sign_in_failed"),
        ({"nonce": "another-browser"}, "sign_in_failed"),
        ({"oid": None}, "sign_in_failed"),
        ({"acct": 1}, "not_uw_member"),
        ({"acct": None}, "missing_account_type"),
    ],
)
def test_requires_a_signed_uw_member_token_for_this_browser_and_app(portal, overrides, error):
    portal.overrides = overrides
    with portal.browser() as client:
        query = portal.begin(client)
        res = client.get(uw.CALLBACK, params=query)
        assert res.headers["location"] == ORIGIN + "/#error=" + error
        assert not client.get("/browser/session").json()["signed_in"]
    with portal.team.connect() as conn:
        assert not conn.execute("SELECT * FROM uw_accounts").fetchall()


def test_rejects_an_invalid_signature(portal):
    # Sign with a different key after the directory's public key has been selected.
    old = portal.key
    portal.provider.keys.get_signing_key_from_jwt = lambda _: type(
        "JWKS", (), {"key": old.public_key()}
    )
    portal.key = rsa.generate_private_key(public_exponent=65537, key_size=2048)
    with portal.browser() as client:
        res = client.get(uw.CALLBACK, params=portal.begin(client))
        assert res.headers["location"].endswith("sign_in_failed")


def test_uw_session_is_private_and_has_no_implicit_project_access(portal, team):
    path = "/browser/operations/get_brief"
    args = {"project_id": "husky"}
    with portal.browser() as client:
        page = client.get("/")
        assert 'src="/access.js"' in page.text
        assert "frame-ancestors 'none'" in page.headers["content-security-policy"]
        assert client.get("/browser/session").json() == {
            "signed_in": False,
            "demo": False,
            "address": RESOURCE,
        }
        headers = portal.login(client, destination="?project=husky#thread=" + str(uuid4()))
        assert client.get("/browser/session").json()["projects"] == []
        assert client.post(path, headers=headers, json=args).status_code == 401
        grant = portal.admit()
        profile = client.get("/browser/session").json()["projects"]
        assert len(profile) == 1 and profile[0]["name"] == "Mina"
        assert [a["name"] for a in profile[0]["agents"]] == ["Pip"]
        for bad in [
            {},
            {"Origin": ORIGIN},
            headers | {"Origin": "https://other.example"},
            headers | {"X-Husky-CSRF": "wrong"},
        ]:
            assert client.post(path, headers=bad, json=args).status_code == 403
        assert client.post(path, headers=headers, json=args).status_code == 200
        assert client.post("/mcp", json={}).status_code == 401
        assert client.post("/v1/operations/get_brief", json=args).status_code == 401
        assert (
            client.post(
                "/mcp", headers={"Authorization": "Bearer " + team.people["Pip"]["token"]}
            ).status_code
            == 401
        )
        with team.connect() as conn:
            admin.project(
                conn,
                "second",
                "Another brief",
                datetime.now(UTC) + timedelta(days=1),
                title="Second project",
            )
            assert (
                client.post(path, headers=headers, json={"project_id": "second"}).status_code == 401
            )
            members.admit(conn, "second", "M", portal.oid)
            admin.revoke(conn, grant)
        assert client.post(path, headers=headers, json=args).status_code == 401
        assert client.post(path, headers=headers, json={"project_id": "second"}).status_code == 200
        key = "__Host-husky-session"
        old = client.cookies[key]
        assert client.post("/browser/logout", headers=headers).status_code == 200
        client.cookies.set(key, old)
        assert not client.get("/browser/session").json()["signed_in"]


def test_invitation_is_private_short_lived_and_can_only_link_a_new_person(portal, team):
    with team.connect() as conn:
        with pytest.raises(ValueError):
            members.invite(conn, "husky", "Mina", [], [])
        first = members.invite(conn, "husky", "New member", ["claude"], ["post"])
        invite = members.invite(conn, "husky", "New member", ["claude"], ["post"])
        assert invite["expires_at"] < datetime.now(UTC) + timedelta(hours=3)
        assert conn.execute(
            "SELECT digest FROM uw_invitations WHERE invitation_id=%s", (invite["invitation_id"],)
        ).fetchone()["digest"] == admin.digest(invite["token"])
    args = {"handle": invite["token"]}
    with portal.browser() as client:
        assert client.post("/browser/invite", json=args).status_code == 401
        headers = portal.login(client, destination="#join=" + invite["token"])
        assert (
            client.post(
                "/browser/invite", headers=headers, json={"handle": first["token"]}
            ).status_code
            == 409
        )
        assert (
            client.post("/browser/invite", headers=headers, json=args).json()["name"]
            == "New member"
        )
        assert not client.get("/browser/session").json()["projects"]
        assert client.post("/browser/join", headers=headers, json=args).status_code == 200
        assert client.post("/browser/join", headers=headers, json=args).status_code == 409
        profile = client.get("/browser/session").json()["projects"][0]
        assert profile["applications"] == ["claude"]
        assert profile["agent_permissions"] == ["post", "read"]
        with team.connect() as conn:
            assert conn.execute(
                "SELECT g.permissions FROM grants g JOIN uw_members m USING(grant_id)"
            ).fetchone()["permissions"] == ["post", "read"]
            conn.execute("UPDATE browser_sessions SET expires_at=clock_timestamp()")
        assert not client.get("/browser/session").json()["signed_in"]


def test_re_admission_preserves_the_operator_and_requires_direct_verification(portal, team):
    with pytest.raises(ValueError, match="sign in"):
        portal.admit()
    with portal.browser() as client:
        portal.login(client)
        with pytest.raises(ValueError, match="existing"):
            portal.admit(existing=False)
        grant = portal.admit()
        with pytest.raises(ValueError, match="already linked"):
            portal.admit()
        with team.connect() as conn:
            admin.revoke(conn, grant)
            another = uuid4()
            conn.execute("INSERT INTO uw_accounts(object_id) VALUES (%s)", (another,))
            with pytest.raises(ValueError, match="linked"):
                members.admit(conn, "husky", "Mina", another, existing=True)
        assert portal.admit() != grant
        assert client.get("/browser/session").json()["projects"][0]["agents"][0]["name"] == "Pip"


def test_shared_board_uses_its_certificate_for_short_lived_client_assertions(monkeypatch, tmp_path):
    import base64

    import jwt
    from cryptography import x509
    from cryptography.hazmat.primitives import hashes, serialization

    key = rsa.generate_private_key(public_exponent=65537, key_size=2048)
    name = x509.Name([x509.NameAttribute(x509.oid.NameOID.COMMON_NAME, "test-board")])
    now = datetime.now(UTC)
    cert = (
        x509.CertificateBuilder()
        .issuer_name(name)
        .subject_name(name)
        .public_key(key.public_key())
        .serial_number(x509.random_serial_number())
        .not_valid_before(now - timedelta(minutes=1))
        .not_valid_after(now + timedelta(minutes=15))
        .sign(key, hashes.SHA256())
    )
    pem = serialization.Encoding.PEM
    (tmp_path / "certificate.pem").write_bytes(cert.public_bytes(pem))
    (tmp_path / "credential.pem").write_bytes(
        key.private_bytes(pem, serialization.PrivateFormat.PKCS8, serialization.NoEncryption())
    )
    monkeypatch.delenv("UW_CLIENT_SECRET", raising=False)
    monkeypatch.setenv("UW_CLIENT_ID", str(uuid4()))
    monkeypatch.setenv("UW_CERTIFICATE_PATH", str(tmp_path / "certificate.pem"))
    with pytest.raises(ValueError, match="UW_PRIVATE_KEY_PATH"):
        uw.NetID.from_env(ORIGIN)
    monkeypatch.setenv("UW_PRIVATE_KEY_PATH", str(tmp_path / "credential.pem"))
    provider = uw.NetID.from_env(ORIGIN)
    credentials = provider.credentials()
    assert "client_secret" not in credentials
    assert credentials["client_assertion_type"].endswith("jwt-bearer")
    token = credentials["client_assertion"]
    fingerprint = base64.urlsafe_b64encode(cert.fingerprint(hashes.SHA256())).decode().rstrip("=")
    assert jwt.get_unverified_header(token)["x5t#S256"] == fingerprint

    def verified(value):
        return jwt.decode(
            value,
            cert.public_key(),
            algorithms=["PS256"],
            issuer=provider.client_id,
            audience=uw.TOKEN_ENDPOINT,
        )

    claims = verified(token)
    assert claims["sub"] == provider.client_id
    assert claims["exp"] - claims["iat"] == 300
    assert claims["jti"] != verified(provider.credentials()["client_assertion"])["jti"]
    monkeypatch.setenv("UW_CLIENT_SECRET", uw.secret())
    with pytest.raises(ValueError, match="either"):
        uw.NetID.from_env(ORIGIN)


def test_migrate_an_existing_project_twice_without_changing_old_access(dsn):
    import psycopg
    from psycopg.rows import dict_row

    from board.core import Credential, perform

    with psycopg.connect(dsn, row_factory=dict_row) as conn, conn.transaction():
        # Recreate the pre-UW schema in this test's disposable namespace.
        conn.execute("""DROP TABLE mcp_rotations,mcp_connections,mcp_requests,mcp_clients,uw_logins,
                      browser_sessions,uw_invitations,uw_members,uw_accounts""")
        conn.execute("ALTER TABLE projects DROP COLUMN title")
        admin.project(conn, "previous", "Existing brief", datetime.now(UTC) + timedelta(days=1))
        who = admin.grant(conn, "previous", "Human", "human", "browser", ["post"])
        admin.upgrade(conn)
        admin.upgrade(conn)
        result = perform(
            conn,
            Credential(digest=admin.digest(who["token"])),
            "get_brief",
            {"project_id": "previous"},
        )
        assert result["name"] == "Human"
        assert conn.execute("SELECT title FROM projects").fetchone()["title"] is None
