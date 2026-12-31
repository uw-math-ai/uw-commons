"""Bind an MCP client's request to a human, a project and one agent the human operates."""

from datetime import timedelta
from urllib.parse import urlencode
from uuid import UUID, uuid4

from pydantic import BaseModel, ConfigDict, Field

from .. import admin
from ..core import Error, Key, invalid, unauthenticated, unavailable
from . import members
from .uw import secret

LABELS = {"codex": "Codex", "claude-code": "Claude Code", "claude": "Claude"}
CLOUD = "https://claude.ai/api/mcp/auth_callback"


def resolve(conn, credential):
    """Recheck these relationships on every call, including after the project lock."""
    if credential.browser_digest:
        found = conn.execute(
            """SELECT m.grant_id,least(s.expires_at,p.ends_at) AS deadline
               FROM browser_sessions s JOIN uw_members m USING(object_id)
               JOIN projects p USING(project_id)
               WHERE s.digest=%s AND s.origin=%s AND m.project_id=%s""",
            (credential.browser_digest, credential.resource, credential.project_id),
        ).fetchone()
    else:
        found = conn.execute(
            """SELECT a.grant_id,least(a.access_expires,h.expires_at,p.ends_at) AS deadline
               FROM mcp_connections a JOIN uw_members m ON a.parent_id=m.grant_id
               JOIN grants h ON h.grant_id=m.grant_id JOIN projects p ON p.project_id=m.project_id
               JOIN grants g ON g.grant_id=a.grant_id AND g.project_id=m.project_id
               JOIN participants worker ON worker.project_id=g.project_id AND worker.actor_id=g.actor_id
               WHERE a.access_digest=%s AND a.resource=%s AND h.revoked_at IS NULL
               AND worker.operator_id=m.actor_id AND worker.kind='agent'
               AND g.permissions <@ m.agent_permissions
               AND split_part(a.application,'-',1)=ANY(m.applications)""",
            (credential.access_digest, credential.resource),
        ).fetchone()
    if not found:
        raise unauthenticated()
    return found


def projects(conn, oid, application=None):
    result = []
    for m in members.memberships(conn, oid):
        if application and application.split("-")[0] not in m["applications"]:
            continue
        visible = {
            k: m[k]
            for k in (
                "project_id",
                "name",
                "title",
                "deadline",
                "applications",
                "agent_permissions",
            )
        }
        visible.update(members.connections(conn, m))
        result.append(visible)
    return result


def pending(conn, session, handle, resource):
    row = conn.execute(
        """UPDATE mcp_requests SET browser=%s WHERE digest=%s AND resource=%s
           AND (browser IS NULL OR browser=%s) AND expires_at>clock_timestamp()
           RETURNING client_id,params""",
        (session.digest, admin.digest(handle), resource, session.digest),
    ).fetchone()
    if not row:
        raise Error(
            "request_expired",
            "This request has ended or belongs to another sign-in. Connect again from the app.",
        )
    return row


def preview(conn, session, handle, resource):
    with conn.transaction():
        row = pending(conn, session, handle, resource)
        params = row["params"]
        return {
            "application": params["application"],
            "callback": params["redirect_uri"],
            "projects": projects(conn, session.oid, params["application"]),
        }


class Decision(BaseModel):
    model_config = ConfigDict(extra="forbid")
    request: str = Field(pattern=r"^[A-Za-z0-9_-]{43}$")
    approve: bool
    project_id: Key | None = None
    agent_id: UUID | None = None
    name: str | None = Field(default=None, max_length=100)
    permissions: list[str] = Field(default_factory=list, max_length=5)


def consent(conn, session, decision, resource):
    with conn.transaction():
        row = pending(conn, session, decision.request, resource)
        params = row["params"]
        conn.execute("DELETE FROM mcp_requests WHERE digest=%s", (admin.digest(decision.request),))
        reply = {"state": params["state"]}
        if not decision.approve:
            reply["error"] = "access_denied"
        else:
            reply["code"] = delegate(conn, session, decision, resource, row)
        # This callback was registered by the client, never submitted by the page.
        return {"url": params["redirect_uri"] + "?" + urlencode(reply)}


def delegate(conn, session, decision, resource, row):
    key = decision.project_id
    params = row["params"]
    app = params["application"]
    conn.execute("SELECT 1 FROM projects WHERE project_id=%s FOR UPDATE", (key,))
    if not conn.execute(
        """SELECT 1 FROM browser_sessions WHERE digest=%s AND object_id=%s
           AND expires_at>clock_timestamp()""",
        (session.digest, session.oid),
    ).fetchone():
        raise unauthenticated()
    membership = next(
        (m for m in members.memberships(conn, session.oid) if m["project_id"] == key), None
    )
    requested = {"read", *decision.permissions}
    if (
        not membership
        or app.split("-")[0] not in membership["applications"]
        or not requested <= set(membership["agent_permissions"])
    ):
        raise unavailable()

    if decision.agent_id is not None:
        if decision.name is not None:
            raise invalid("Choose an existing agent or enter a new name.")
        agents = members.connections(conn, membership)["agents"]
        name = next((p["name"] for p in agents if p["actor_id"] == decision.agent_id), None)
        if not name:
            raise unavailable()
    else:
        name = (decision.name or "").strip()
        if not name or not name.isprintable():
            raise invalid("Give the new agent a name.")
        if conn.execute(
            "SELECT 1 FROM participants WHERE project_id=%s AND name=%s", (key, name)
        ).fetchone():
            raise invalid("That name is in use. Select your existing agent or choose another name.")
    try:
        grant = admin.grant(
            conn,
            key,
            name,
            "agent",
            LABELS[app],
            requested,
            operator=membership["name"],
            issuer=members.INTERNAL,
            subject=str(uuid4()),
            expires_at=membership["deadline"],
        )
    except ValueError as exc:
        raise invalid(str(exc)) from None
    code = secret()
    conn.execute(
        """INSERT INTO mcp_connections(grant_id,parent_id,client_id,application,resource,scopes,
           redirect_uri,challenge,code_digest) VALUES(%s,%s,%s,%s,%s,%s,%s,%s,%s)""",
        (
            grant["grant_id"],
            membership["grant_id"],
            row["client_id"],
            app,
            resource,
            params["scopes"],
            params["redirect_uri"],
            params["code_challenge"],
            admin.digest(code),
        ),
    )
    return code


def exchange(conn, client_id, resource, token, *, refresh):
    """Issue credentials once, under the project lock. Retain only their digests."""
    hashed = admin.digest(token)
    with conn.transaction():
        # Always lock in project order, as in perform() and admin.revoke().
        match = (
            "(c.refresh_digest=%s OR c.grant_id=(SELECT grant_id FROM mcp_rotations WHERE digest=%s))"
            if refresh
            else "c.code_digest=%s"
        )
        args = (hashed, hashed) if refresh else (hashed,)
        found = conn.execute(
            f"""SELECT p.project_id,c.grant_id FROM projects p
            JOIN grants g USING(project_id) JOIN mcp_connections c ON g.grant_id=c.grant_id
            WHERE c.client_id=%s AND c.resource=%s AND {match} FOR UPDATE OF p""",
            (client_id, resource, *args),
        ).fetchone()
        if not found:
            return None
        info = conn.execute(
            """SELECT c.*,clock_timestamp() AS now,least(g.expires_at,h.expires_at,p.ends_at) AS deadline
               FROM mcp_connections c JOIN grants g ON g.grant_id=c.grant_id
               JOIN projects p ON g.project_id=p.project_id
               JOIN grants h ON h.grant_id=c.parent_id AND h.project_id=g.project_id
               JOIN uw_members m ON h.grant_id=m.grant_id
               WHERE c.grant_id=%s AND g.revoked_at IS NULL AND h.revoked_at IS NULL
               AND g.permissions <@ m.agent_permissions
               AND split_part(c.application,'-',1)=ANY(m.applications) FOR UPDATE OF c""",
            (found["grant_id"],),
        ).fetchone()
        if not info or info["deadline"] <= info["now"]:
            return None
        if refresh:
            if info["refresh_digest"] != hashed:
                admin.revoke(conn, info["grant_id"])
                return None
            conn.execute("INSERT INTO mcp_rotations VALUES (%s,%s)", (hashed, info["grant_id"]))
        elif info["code_digest"] != hashed or info["code_expires"] <= info["now"]:
            return None
        access = "hba_" + secret()
        renewal = "hbr_" + secret()
        end = min(info["deadline"], info["now"] + timedelta(hours=1))
        conn.execute(
            """UPDATE mcp_connections SET code_digest=NULL,connected_at=coalesce(connected_at,clock_timestamp()),
               access_digest=%s,access_expires=%s,refresh_digest=%s WHERE grant_id=%s""",
            (admin.digest(access), end, admin.digest(renewal), info["grant_id"]),
        )
        return {
            "access_token": access,
            "refresh_token": renewal,
            "expires_in": max(1, int((end - info["now"]).total_seconds())),
            "scope": " ".join(info["scopes"]),
        }
