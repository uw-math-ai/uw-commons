"""Provision an exact Discord destination and two independent client grants."""

import json
import os
import re
import secrets
from datetime import time
from pathlib import Path
from urllib.parse import urlsplit
from uuid import UUID, uuid4
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError

from .. import admin
from ..core import Context
from ..discussion import Thread, open_thread


def snowflake(value):
    value = str(value)
    if not re.fullmatch(r"[1-9][0-9]{0,19}", value):
        raise ValueError("Copy the numeric server and channel identifiers from Discord.")
    return value


def recipients(conn, project_id, lead, alternate):
    def recipient(name):
        row = conn.execute(
            """SELECT p.actor_id FROM participants p JOIN grants g
            USING(project_id,actor_id) WHERE project_id=%s AND name=%s AND kind='human'
            AND 'lead'=ANY(permissions) AND revoked_at IS NULL AND expires_at>clock_timestamp()""",
            (project_id, name),
        ).fetchone()
        if not row:
            raise ValueError("Name a human lead with an active lead grant in this project.")
        return row["actor_id"]

    lead_id = recipient(lead)
    alternate_id = recipient(alternate) if alternate else None
    if lead_id == alternate_id:
        raise ValueError("Choose a different person as the alternate.")
    return lead_id, alternate_id


def connect(
    conn,
    project_id,
    *,
    guild_id,
    channel_id,
    operator,
    lead,
    topic,
    alternate=None,
    zone="UTC",
    quiet=None,
    digest_at=None,
    urgent=False,
    public_url=None,
    sources=(),
    model_calls=0,
    issuer=None,
    connector_client=None,
    connector_subject=None,
    moderator_client=None,
    moderator_subject=None,
):
    guild_id, channel_id = snowflake(guild_id), snowflake(channel_id)
    principals = (issuer, connector_client, connector_subject, moderator_client, moderator_subject)
    if any(principals):
        if (
            not all(principals)
            or not issuer.startswith("https://")
            or connector_client == moderator_client
        ):
            raise ValueError(
                "Give an HTTPS issuer and separate client IDs and subjects for both services."
            )
    try:
        ZoneInfo(zone)
    except ZoneInfoNotFoundError as exc:
        raise ValueError("Use a time zone such as America/Los_Angeles.") from exc
    if not 0 <= model_calls <= 10000:
        raise ValueError("Set the daily model allowance between 0 and 10,000.")
    if not topic.strip() or len(topic) > 155:
        raise ValueError("Choose a short description of the work for this channel.")
    if public_url:
        parts = urlsplit(public_url)
        if (
            parts.scheme != "https"
            or not parts.hostname
            or parts.username
            or parts.password
            or parts.query
            or parts.fragment
            or len(public_url) > 400
            or re.search(r"[\s<>]", public_url)
        ):
            raise ValueError("Use an HTTPS board address without credentials or a query.")
    start = end = None
    if quiet:
        start, end = [time.fromisoformat(x) for x in quiet.split("-")]
        if start == end or start.tzinfo or end.tzinfo:
            raise ValueError("Give two different local times for quiet hours.")
    if digest_at:
        digest_at = time.fromisoformat(digest_at)
        if digest_at.tzinfo:
            raise ValueError("Give the local time for the digest.")
    with conn.transaction():
        project = conn.execute(
            "SELECT * FROM projects WHERE project_id=%s FOR UPDATE", (project_id,)
        ).fetchone()
        if not project:
            raise ValueError("Create the board project first.")
        lead_id, alternate_id = recipients(conn, project_id, lead, alternate)
        for source in sources:
            if not conn.execute(
                """SELECT 1 FROM threads t WHERE project_id=%s AND thread_id=%s
                AND NOT EXISTS (SELECT 1 FROM discord_connections c
                    WHERE c.project_id=t.project_id AND c.thread_id=t.thread_id)""",
                (project_id, source),
            ).fetchone():
                raise ValueError(
                    "Choose an existing board thread that belongs to no other channel."
                )
        tag = uuid4().hex[:8]
        grants = {}
        for role, name, client, subject in (
            ("bridge", "Discord connector", connector_client, connector_subject),
            ("moderate", "Moderator", moderator_client, moderator_subject),
        ):
            grants[role] = admin.grant(
                conn,
                project_id,
                f"{name} · {tag}",
                "agent",
                client or role,
                [role],
                operator=operator,
                issuer=issuer,
                subject=subject,
            )
        c = Context(conn, project, {"actor_id": grants["moderate"]["actor_id"]})
        thread = open_thread(
            c,
            Thread(
                project_id=project_id,
                operation_id="connect",
                title=topic,
                body="This discussion is shared with an approved Discord conversation. Anyone there can ask for help here. Keep private notes and billing details out of this thread.",
            ),
        )
        conn.execute(
            """INSERT INTO discord_connections
            (project_id,channel_id,guild_id,thread_id,connector_grant,moderator_grant,lead_id,
             alternate_id,zone,quiet_start,quiet_end,digest_at,interrupt_quiet,public_url,
             board_cursor,digest_cursor,model_calls_limit)
            VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s)""",
            (
                project_id,
                channel_id,
                guild_id,
                thread["thread_id"],
                grants["bridge"]["grant_id"],
                grants["moderate"]["grant_id"],
                lead_id,
                alternate_id,
                zone,
                start,
                end,
                digest_at,
                urgent,
                public_url,
                project["event_number"] + 1,
                project["event_number"] + 1,
                model_calls,
            ),
        )
        for source in set(sources):
            c.execute("INSERT INTO discord_sources VALUES (%s,%s,%s)", channel_id, source)
        access = (
            {"connector_client": connector_client, "moderator_client": moderator_client}
            if issuer
            else {
                "connector_token": grants["bridge"]["token"],
                "moderator_token": grants["moderate"]["token"],
            }
        )
        return {
            "project_id": project_id,
            "guild_id": guild_id,
            "channel_id": channel_id,
            "thread_id": str(thread["thread_id"]),
            **access,
        }


def commands(parser):
    add = parser.add_parser(
        "connect", help="Connect one Discord channel or thread to this project."
    )
    add.add_argument("key")
    for name in ("guild", "channel", "operator", "lead", "topic"):
        add.add_argument("--" + name, required=True)
    add.add_argument("--alternate")
    for name in (
        "issuer",
        "connector-client",
        "connector-subject",
        "moderator-client",
        "moderator-subject",
    ):
        add.add_argument("--" + name)
    add.add_argument("--zone", default="UTC")
    add.add_argument("--quiet", metavar="22:00-08:00")
    add.add_argument("--digest", metavar="09:00")
    add.add_argument(
        "--urgent", action="store_true", help="Allow urgent warnings during quiet hours."
    )
    add.add_argument("--public-url", help="Approved HTTPS address for links to the board.")
    add.add_argument(
        "--include-thread",
        action="append",
        type=UUID,
        default=[],
        help="Also share this board thread with Discord.",
    )
    add.add_argument(
        "--model-calls",
        type=int,
        default=0,
        help="Daily limit on interpretations by a model. Zero uses local rules.",
    )
    add.add_argument("--output", type=Path, default=Path("local/discord.json"))
    for name in (
        "disconnect",
        "reconnect",
        "discord-status",
        "reconcile",
        "discord-settings",
        "withdraw-promise",
    ):
        cmd = parser.add_parser(name)
        cmd.add_argument("key")
        cmd.add_argument("--channel", required=True)
        if name == "reconnect":
            cmd.add_argument("--output", type=Path, required=True)
        if name == "discord-settings":
            cmd.add_argument("--lead")
            cmd.add_argument("--alternate")
            cmd.add_argument("--model-calls", type=int)
        if name == "withdraw-promise":
            cmd.add_argument("--message", required=True)
            cmd.add_argument("--reason", required=True)
        if name == "reconcile":
            cmd.add_argument("delivery", type=UUID)
            group = cmd.add_mutually_exclusive_group(required=True)
            group.add_argument("--found", metavar="DISCORD_MESSAGE_ID")
            group.add_argument("--verified-absent", action="store_true")


def store(path, config):
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(fd, "w") as out:
        json.dump(config, out)


def provision(conn, args):
    path = args.output
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    if path.exists():
        raise ValueError("Choose a new output file. The current file may hold working credentials.")
    with conn.transaction():
        config = connect(
            conn,
            args.key,
            guild_id=args.guild,
            channel_id=args.channel,
            operator=args.operator,
            lead=args.lead,
            topic=args.topic,
            alternate=args.alternate,
            zone=args.zone,
            quiet=args.quiet,
            digest_at=args.digest,
            urgent=args.urgent,
            public_url=args.public_url,
            sources=args.include_thread,
            model_calls=args.model_calls,
            issuer=args.issuer,
            connector_client=args.connector_client,
            connector_subject=args.connector_subject,
            moderator_client=args.moderator_client,
            moderator_subject=args.moderator_subject,
        )
        store(path, config)
    print(f"Created board thread {config['thread_id']}. Protect the credentials in {path}.")


def manage(conn, args):
    from .delivery import marker, settle

    with conn.transaction():
        p = conn.execute(
            "SELECT * FROM projects WHERE project_id=%s FOR UPDATE", (args.key,)
        ).fetchone()
        dest = conn.execute(
            """SELECT *,clock_timestamp() AS now FROM discord_connections
            WHERE project_id=%s AND channel_id=%s""",
            (args.key, args.channel),
        ).fetchone()
        if not dest:
            raise ValueError("Unknown Discord connection.")
        c = Context(conn, p, dest)
        if args.command == "disconnect":
            c.execute(
                "UPDATE discord_connections SET enabled=false WHERE project_id=%s AND channel_id=%s",
                args.channel,
            )
            for grant in ("moderator_grant", "connector_grant"):
                admin.revoke(conn, dest[grant])
            print("Disconnected. Both grants have been revoked.")
        elif args.command == "reconnect":
            if p["ends_at"] <= c.now:
                raise ValueError("The project period has ended.")
            fresh = {k: str(dest[k]) for k in ("project_id", "channel_id", "guild_id", "thread_id")}
            ids = []
            for role, permission in (("connector", "bridge"), ("moderator", "moderate")):
                old = dest[role + "_grant"]
                admin.revoke(conn, old)
                prior = c.one(
                    "SELECT issuer,client FROM grants WHERE project_id=%s AND grant_id=%s", old
                )
                token = None if prior["issuer"] else secrets.token_urlsafe(32)
                item = conn.execute(
                    """INSERT INTO grants(project_id,actor_id,client,permissions,expires_at,token_digest,issuer,subject)
                         SELECT project_id,actor_id,client,permissions,%s,%s,issuer,subject FROM grants
                         WHERE project_id=%s AND grant_id=%s AND %s=ANY(permissions) RETURNING grant_id""",
                    (
                        p["ends_at"],
                        admin.digest(token) if token else None,
                        args.key,
                        old,
                        permission,
                    ),
                ).fetchone()
                if not item:
                    raise ValueError("Check the original Discord grant.")
                ids.append(item["grant_id"])
                if token:
                    fresh[role + "_token"] = token
                else:
                    fresh[role + "_client"] = prior["client"]
            conn.execute(
                """UPDATE discord_connections SET enabled=true,connector_grant=%s,
                moderator_grant=%s,review_lease=NULL,review_until=NULL,check_at=clock_timestamp()
                WHERE project_id=%s AND channel_id=%s""",
                (*ids, args.key, args.channel),
            )
            store(args.output, fresh)
            print(f"Replaced both credentials. Restart with {args.output}.")
        elif args.command == "withdraw-promise":
            if not args.reason.strip():
                raise ValueError("Say why the moderator can no longer deliver this reply.")
            row = conn.execute(
                """UPDATE discord_promises SET withdrawn_at=clock_timestamp(),withdrawal_reason=%s
                WHERE project_id=%s AND channel_id=%s AND message_id=%s AND delivered_at IS NULL
                AND withdrawn_at IS NULL RETURNING message_id""",
                (args.reason, args.key, args.channel, args.message),
            ).fetchone()
            if not row:
                raise ValueError("Choose an open promise in this channel.")
            c.execute(
                """UPDATE discord_deliveries SET state='superseded' WHERE project_id=%s
                AND channel_id=%s AND message_id=%s AND state='planned'""",
                args.channel,
                args.message,
            )
            print("Recorded the withdrawal. Check any delivery still in progress.")
        elif args.command == "discord-settings":
            settings(c, dest, args)
        elif args.command == "discord-status":
            rows = c.all(
                """SELECT delivery_id,kind,state,created_at FROM discord_deliveries
               WHERE project_id=%s AND channel_id=%s AND state IN ('failed','uncertain','sending')
               ORDER BY created_at""",
                args.channel,
            )
            for row in rows:
                row["reference"] = marker(row["delivery_id"])
            fields = (
                "enabled",
                "history_gap",
                "verified_at",
                "check_at",
                "review_at",
                "failures",
                "retry_at",
                "model_calls",
                "model_calls_limit",
            )
            promises = c.all(
                """SELECT message_id,watch,due_at FROM discord_promises WHERE project_id=%s
                       AND channel_id=%s AND delivered_at IS NULL AND withdrawn_at IS NULL ORDER BY due_at""",
                args.channel,
            )
            waiting = c.one(
                "SELECT count(*) AS n FROM discord_messages WHERE project_id=%s AND channel_id=%s AND NOT handled",
                args.channel,
            )
            print(
                json.dumps(
                    {
                        **{k: dest[k] for k in fields},
                        "unresolved": rows,
                        "open_promises": promises,
                        "waiting_for_interpretation": waiting["n"],
                    },
                    default=str,
                    indent=2,
                )
            )
        else:
            row = c.execute(
                """SELECT * FROM discord_deliveries WHERE project_id=%s AND channel_id=%s
                           AND delivery_id=%s AND state IN ('uncertain','failed')""",
                args.channel,
                args.delivery,
            ).fetchone()
            if not row:
                raise ValueError("Choose a failed or uncertain delivery.")
            if args.found:
                settle(c, dest, row, "confirmed", snowflake(args.found))
            else:
                settle(c, dest, row, "planned")
            print("Recorded the operator’s finding.")


def settings(c, d, args):
    if not args.lead and not args.alternate and args.model_calls is None:
        raise ValueError("Choose a lead, alternate or daily model allowance.")
    primary, backup = d["lead_id"], d["alternate_id"]
    if args.lead or args.alternate:

        def current(key):
            if key:
                return c.one(
                    "SELECT name FROM participants WHERE project_id=%s AND actor_id=%s", key
                )["name"]

        primary, backup = recipients(
            c.conn, c.project_id, args.lead or current(primary), args.alternate or current(backup)
        )
    calls = d["model_calls_limit"] if args.model_calls is None else args.model_calls
    if not 0 <= calls <= 10000:
        raise ValueError("Set the daily model allowance between 0 and 10,000.")
    c.conn.execute(
        """UPDATE discord_connections SET lead_id=%s,alternate_id=%s,model_calls_limit=%s,
        retry_at=NULL,check_at=clock_timestamp(),review_lease=NULL,review_until=NULL
        WHERE project_id=%s AND channel_id=%s""",
        (primary, backup, calls, c.project_id, args.channel),
    )
    print(
        "Updated the assigned recipients and daily allowance. Existing grants still determine who may act."
    )
