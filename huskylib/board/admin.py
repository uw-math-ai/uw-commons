"""Provision project roles. Registering a client never grants a role."""

import hashlib
import secrets
from datetime import datetime
from pathlib import Path
from uuid import uuid4

from .core import Key

PERMISSIONS = {
    "human": {"read", "post", "review", "decide", "lead", "expert"},
    "agent": {"read", "post", "work", "explore", "spend", "review"},
    "runner": {"read", "run"},
}


SERVICE_PERMISSIONS = {"bridge", "moderate"}


def upgrade(conn):
    """Apply each additive migration once, including on an existing board."""
    with conn.transaction():
        conn.execute("LOCK TABLE projects IN SHARE ROW EXCLUSIVE MODE")
        if not conn.execute(
            "SELECT 1 FROM pg_class WHERE relnamespace=current_schema()::regnamespace AND relname='discord_connections'"
        ).fetchone():
            conn.execute(Path(__file__).with_name("channels").joinpath("schema.sql").read_text())
        if not conn.execute(
            "SELECT 1 FROM pg_class WHERE relnamespace=current_schema()::regnamespace AND relname='uw_members'"
        ).fetchone():
            conn.execute(Path(__file__).with_name("access").joinpath("schema.sql").read_text())


def initialize(conn):
    with conn.transaction():
        conn.execute(Path(__file__).with_name("schema.sql").read_text())
        upgrade(conn)


def project(conn, key: Key, brief: str, ends_at: datetime, minutes=0, *, title=None):
    from pydantic import TypeAdapter

    key = TypeAdapter(Key).validate_python(key)
    if minutes < 0 or not brief.strip() or ends_at.tzinfo is None:
        raise ValueError("Choose a brief, a deadline with time zone, and a nonnegative budget.")
    with conn.transaction():
        conn.execute(
            """INSERT INTO projects(project_id,brief,starts_at,ends_at)
               VALUES (%s,%s,clock_timestamp(),%s)""",
            (key, brief, ends_at),
        )
        if title:
            conn.execute("UPDATE projects SET title=%s WHERE project_id=%s", (title, key))
        for purpose, amount in [("planned", minutes - minutes // 5), ("exploration", minutes // 5)]:
            conn.execute(
                "INSERT INTO allocations (project_id,purpose,minutes) VALUES (%s,%s,%s)",
                (key, purpose, amount),
            )


def digest(token: str):
    return hashlib.sha256(token.encode()).digest()


def grant(
    conn,
    key,
    name,
    kind,
    client,
    permissions,
    *,
    operator=None,
    expires_at=None,
    invitations=False,
    per_request=0,
    per_investigation=0,
    issuer=None,
    subject=None,
):
    permissions = set(permissions)
    service = bool(permissions & SERVICE_PERMISSIONS)
    if service:
        if kind != "agent" or len(permissions) != 1:
            raise ValueError("A Discord service needs a dedicated agent and one permission.")
    else:
        permissions.add("read")
    if not service and not permissions <= PERMISSIONS[kind]:
        raise ValueError(f"The actions allowed for {kind} are {sorted(PERMISSIONS[kind])}.")
    if (kind == "human") != (operator is None):
        raise ValueError("Specify a human operator for each agent or runner only.")
    if ("explore" in permissions or "spend" in permissions) and "work" not in permissions:
        raise ValueError("A worker needs work permission before exploring or spending.")
    if "explore" in permissions and "post" not in permissions:
        raise ValueError("An agent needs post permission to propose an experiment.")
    if bool(issuer) != bool(subject):
        raise ValueError("For sign-in through a provider, give both issuer and subject.")
    if expires_at and expires_at.tzinfo is None:
        raise ValueError("Include a time zone for the grant’s expiry.")
    if not all(x.strip() for x in (name, client)):
        raise ValueError("Enter the name and client.")
    with conn.transaction():
        plan = conn.execute(
            "SELECT ends_at FROM projects WHERE project_id=%s FOR UPDATE", (key,)
        ).fetchone()
        if not plan:
            raise ValueError("Create the project first.")
        person = conn.execute(
            "SELECT * FROM participants WHERE project_id=%s AND name=%s", (key, name)
        ).fetchone()
        if person and (
            service
            or conn.execute(
                "SELECT 1 FROM grants WHERE project_id=%s AND actor_id=%s AND permissions && %s::text[]",
                (key, person["actor_id"], list(SERVICE_PERMISSIONS)),
            ).fetchone()
        ):
            raise ValueError("Choose a separate identity for each Discord service.")
        actor_id = person["actor_id"] if person else uuid4()
        operator_id = actor_id
        if operator is not None:
            owner = conn.execute(
                "SELECT actor_id FROM participants WHERE project_id=%s AND kind='human' AND name=%s",
                (key, operator),
            ).fetchone()
            if not owner:
                raise ValueError("Register the human operator first.")
            operator_id = owner["actor_id"]
        if person and (person["kind"] != kind or person["operator_id"] != operator_id):
            raise ValueError("This identity exists with a different role or operator.")
        if not person:
            conn.execute(
                """INSERT INTO participants
                   (project_id,actor_id,kind,name,operator_id,accepts_invitations)
                   VALUES (%s,%s,%s,%s,%s,%s)""",
                (key, actor_id, kind, name, operator_id, invitations),
            )
        token = None if issuer else secrets.token_urlsafe(32)
        row = conn.execute(
            """INSERT INTO grants (project_id,actor_id,client,permissions,expires_at,token_digest,
               per_request,per_investigation,issuer,subject)
               VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s,%s) RETURNING grant_id,actor_id""",
            (
                key,
                actor_id,
                client,
                sorted(permissions),
                expires_at or plan["ends_at"],
                digest(token) if token else None,
                per_request,
                per_investigation,
                issuer,
                subject,
            ),
        ).fetchone()
        return {**row, "token": token}


def revoke(conn, grant_id):
    from .core import Context
    from .work import ready_state

    with conn.transaction():
        project = conn.execute(
            """SELECT p.* FROM projects p JOIN grants g USING (project_id)
               WHERE grant_id=%s FOR UPDATE OF p""",
            (grant_id,),
        ).fetchone()
        if not project:
            raise ValueError("Unknown grant.")
        row = conn.execute(
            """UPDATE grants SET revoked_at=coalesce(revoked_at,clock_timestamp())
               WHERE grant_id=%s RETURNING actor_id,project_id""",
            (grant_id,),
        ).fetchone()
        c = Context(conn, project, row)
        # Ending an operator's membership also ends the grants they delegated.
        children = conn.execute(
            """SELECT a.grant_id FROM mcp_connections a JOIN grants g USING (grant_id)
               WHERE a.parent_id=%s AND g.revoked_at IS NULL""",
            (grant_id,),
        ).fetchall()
        for child in children:
            revoke(conn, child["grant_id"])
        ended = c.all(
            """UPDATE attempts a SET outcome='revoked' FROM sessions s
               WHERE a.project_id=%s AND a.project_id=s.project_id AND a.session_id=s.session_id
               AND s.grant_id=%s AND a.outcome IS NULL RETURNING a.attempt_id,a.task_id""",
            grant_id,
        )
        for attempt in ended:
            c.execute(
                """UPDATE jobs SET state='stopping' WHERE project_id=%s AND task_id=%s
                   AND state IN ('authorized','running')""",
                attempt["task_id"],
            )
            task = c.set_state(attempt["task_id"], ready_state(c, attempt["task_id"]))
            c.event("claim_revoked", attempt["attempt_id"], task["thread_id"], system=True)
