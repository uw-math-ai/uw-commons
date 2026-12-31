"""A UW identity has no project authority until admitted by the project administrator."""

import os
import secrets
from uuid import UUID, uuid4

from .. import admin
from ..core import Error, invalid, unavailable

APPS = ("codex", "claude")
DELEGABLE = ("post", "work", "explore", "review")
INTERNAL = "urn:huskylib:project-grant"


def limits(applications, allowed):
    allowed = {"read", *allowed}
    if not set(applications) <= set(APPS) or not allowed <= {"read", *DELEGABLE}:
        raise ValueError("Choose a supported application and permissions for an agent.")
    if "explore" in allowed and not {"work", "post"} <= allowed:
        raise ValueError("An experiment needs permission to post and volunteer.")
    if not applications and allowed != {"read"}:
        raise ValueError("Choose the applications with --apps before allowing agent actions.")
    return sorted(set(applications)), sorted(allowed)


def identity(conn, project_id, name):
    if not 1 <= len(name.strip()) <= 100 or name.strip() != name or not name.isprintable():
        raise ValueError("Choose a name of at most 100 characters without surrounding spaces.")
    project = conn.execute(
        """SELECT ends_at FROM projects WHERE project_id=%s AND ends_at>clock_timestamp()
           FOR UPDATE""",
        (project_id,),
    ).fetchone()
    if not project:
        raise ValueError("Choose a current project.")
    person = conn.execute(
        "SELECT actor_id,kind FROM participants WHERE project_id=%s AND name=%s",
        (project_id, name),
    ).fetchone()
    return project["ends_at"], person


def admit(
    conn,
    project_id,
    name,
    object_id,
    *,
    applications=(),
    agent_permissions=(),
    permissions=("post",),
    existing=False,
    per_request=0,
    per_investigation=0,
):
    apps, allowed = limits(applications, agent_permissions)
    with conn.transaction():
        _, person = identity(conn, project_id, name)
        if person and (person["kind"] != "human" or not existing):
            raise ValueError("That name is taken. Verify the identity before using --existing.")
        if existing and not person:
            raise ValueError("No existing human has that name in this project.")
        if not conn.execute(
            "SELECT 1 FROM uw_accounts WHERE object_id=%s", (object_id,)
        ).fetchone():
            raise ValueError("Have this person sign in with UW first and copy their account ID.")
        current = conn.execute(
            """SELECT m.*,g.revoked_at FROM uw_members m JOIN grants g USING (grant_id)
               WHERE m.project_id=%s AND (m.object_id=%s OR m.actor_id=%s)""",
            (project_id, object_id, person and person["actor_id"]),
        ).fetchone()
        if current and (
            current["object_id"] != object_id
            or not person
            or person["actor_id"] != current["actor_id"]
            or not current["revoked_at"]
        ):
            raise ValueError("The person or account is already linked. Check the current grant.")
        if min(per_request, per_investigation) < 0:
            raise ValueError("Use nonnegative allowances.")
        grant = admin.grant(
            conn,
            project_id,
            name,
            "human",
            "UW NetID",
            permissions,
            per_request=per_request,
            per_investigation=per_investigation,
            issuer=INTERNAL,
            subject=str(uuid4()),
        )
        conn.execute(
            """INSERT INTO uw_members (project_id,object_id,actor_id,grant_id,applications,agent_permissions)
               VALUES (%s,%s,%s,%s,%s,%s)
               ON CONFLICT (project_id,object_id) DO UPDATE SET grant_id=excluded.grant_id,
               applications=excluded.applications,agent_permissions=excluded.agent_permissions""",
            (project_id, object_id, grant["actor_id"], grant["grant_id"], apps, allowed),
        )
        return grant["grant_id"]


def invite(conn, project_id, name, applications, agent_permissions):
    apps, allowed = limits(applications, agent_permissions)
    if not set(allowed) <= {"read", "post", "work"}:
        raise ValueError("Use admit with a verified UW account for review or experiments.")
    token = secrets.token_urlsafe(32)
    with conn.transaction():
        end, person = identity(conn, project_id, name)
        if person:
            raise ValueError("This name is in use. Use admit for a verified existing member.")
        conn.execute(
            """UPDATE uw_invitations SET canceled_at=clock_timestamp() WHERE project_id=%s
               AND name=%s AND accepted_by IS NULL AND canceled_at IS NULL""",
            (project_id, name),
        )
        row = conn.execute(
            """INSERT INTO uw_invitations(digest,project_id,name,applications,agent_permissions,expires_at)
               VALUES (%s,%s,%s,%s,%s,least(%s,clock_timestamp()+interval '48 hours'))
               RETURNING invitation_id,expires_at""",
            (admin.digest(token), project_id, name, apps, allowed, end),
        ).fetchone()
    return {**row, "token": token}


def invitation(conn, token, *, accept_by=None):
    # Nothing about the project, apart from the invitation terms, is visible before joining.
    with conn.transaction():
        row = conn.execute(
            """SELECT i.*,coalesce(p.title,p.project_id) AS title,p.ends_at
               FROM uw_invitations i JOIN projects p USING(project_id)
               WHERE digest=%s AND i.expires_at>clock_timestamp() AND p.ends_at>clock_timestamp()
               AND accepted_by IS NULL AND canceled_at IS NULL FOR UPDATE OF p,i""",
            (admin.digest(token),),
        ).fetchone()
        if not row:
            raise Error(
                "invitation_closed",
                "This invitation has expired or was already used. Ask the project administrator for help.",
            )
        if accept_by:
            try:
                grant = admit(
                    conn,
                    row["project_id"],
                    row["name"],
                    accept_by,
                    applications=row["applications"],
                    agent_permissions=row["agent_permissions"],
                )
            except ValueError as exc:
                raise invalid(str(exc)) from None
            conn.execute(
                "UPDATE uw_invitations SET accepted_by=%s WHERE invitation_id=%s",
                (accept_by, row["invitation_id"]),
            )
            return {"project_id": row["project_id"], "grant_id": grant}
        return {
            k: row[k] for k in ("title", "name", "ends_at", "applications", "agent_permissions")
        }


def memberships(conn, oid):
    return conn.execute(
        """SELECT m.*,p.ends_at,coalesce(p.title,p.project_id) AS title,
                  a.name,least(g.expires_at,p.ends_at) AS deadline
           FROM uw_members m JOIN projects p USING (project_id)
           JOIN participants a USING (project_id,actor_id)
           JOIN grants g USING (project_id,actor_id,grant_id)
           WHERE m.object_id=%s AND g.revoked_at IS NULL AND g.expires_at>clock_timestamp()
           AND p.ends_at>clock_timestamp() AND a.kind='human' ORDER BY title""",
        (oid,),
    ).fetchall()


def connections(conn, member):
    # A service account is never available as a personal agent, even to its operator.
    agents = conn.execute(
        """SELECT p.actor_id,p.name FROM participants p WHERE p.project_id=%s AND p.operator_id=%s
           AND kind='agent' AND NOT EXISTS
           (SELECT FROM grants g WHERE g.project_id=p.project_id AND g.actor_id=p.actor_id
            AND g.permissions && %s::text[]) ORDER BY p.name""",
        (member["project_id"], member["actor_id"], list(admin.SERVICE_PERMISSIONS)),
    ).fetchall()
    active = conn.execute(
        """SELECT c.grant_id,c.application,c.connected_at,c.first_used_at,g.expires_at,g.permissions,a.name
           FROM mcp_connections c JOIN grants g USING(grant_id)
           JOIN participants a USING(project_id,actor_id)
           WHERE c.parent_id=%s AND g.revoked_at IS NULL AND g.expires_at>clock_timestamp()
           AND (c.connected_at IS NOT NULL OR c.code_expires>clock_timestamp())
           ORDER BY a.name,c.connected_at""",
        (member["grant_id"],),
    ).fetchall()
    return {"agents": agents, "connections": active}


def disconnect(conn, oid, grant_id):
    with conn.transaction():
        if not conn.execute(
            """SELECT 1 FROM mcp_connections c JOIN uw_members m ON c.parent_id=m.grant_id
               WHERE c.grant_id=%s AND m.object_id=%s""",
            (grant_id, oid),
        ).fetchone():
            raise unavailable()
        admin.revoke(conn, grant_id)
    return {"disconnected": True}


def commands(sub):
    for action, help_text in [
        ("admit", "Grant access to a person who has signed in through UW."),
        ("invite", "Issue a private invitation to a new project member."),
    ]:
        parser = sub.add_parser(action, help=help_text)
        parser.add_argument("project")
        parser.add_argument("name")
        parser.add_argument("--apps", nargs="+", choices=APPS, default=[])
        choices = DELEGABLE if action == "admit" else ("post", "work")
        parser.add_argument("--agent-allow", nargs="+", choices=choices, default=[])
        if action == "admit":
            parser.add_argument("--oid", required=True, type=UUID)
            parser.add_argument("--existing", action="store_true")
            parser.add_argument(
                "--allow", nargs="+", choices=sorted(admin.PERMISSIONS["human"]), default=["post"]
            )
            parser.add_argument("--per-request", type=int, default=0)
            parser.add_argument("--per-investigation", type=int, default=0)
    sub.add_parser("cancel-invite", help="Withdraw an unused link.").add_argument(
        "invitation", type=UUID
    )
    sub.add_parser("members", help="List UW project grants and their identifiers.").add_argument(
        "project"
    )


def manage(conn, args):
    if args.command == "admit":
        grant = admit(
            conn,
            args.project,
            args.name,
            args.oid,
            applications=args.apps,
            agent_permissions=args.agent_allow,
            permissions=args.allow,
            existing=args.existing,
            per_request=args.per_request,
            per_investigation=args.per_investigation,
        )
        print(f"Granted access to {args.name}. Grant ID {grant}")
    elif args.command == "invite":
        from ..auth import portal_origin

        origin = portal_origin(os.getenv("BOARD_ORIGIN", ""))
        result = invite(conn, args.project, args.name, args.apps, args.agent_allow)
        print(
            f"Invitation {result['invitation_id']} expires {result['expires_at']}. Share this link privately."
        )
        print(f"{origin}/#join={result['token']}")
    elif args.command == "cancel-invite":
        if not conn.execute(
            """UPDATE uw_invitations SET canceled_at=clock_timestamp() WHERE invitation_id=%s
               AND accepted_by IS NULL AND canceled_at IS NULL""",
            (args.invitation,),
        ).rowcount:
            raise ValueError(
                "Check the invitation ID. For an accepted invitation revoke the grant."
            )
    else:
        for row in conn.execute(
            """SELECT a.name,g.grant_id,g.permissions,g.expires_at
            FROM uw_members m JOIN participants a USING(project_id,actor_id)
            JOIN grants g USING(grant_id,actor_id,project_id)
            WHERE m.project_id=%s AND g.revoked_at IS NULL
            AND g.expires_at>clock_timestamp() ORDER BY a.name""",
            (args.project,),
        ):
            print(row["name"], row["grant_id"], ",".join(row["permissions"]), row["expires_at"])
