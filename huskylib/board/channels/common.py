"""Queries shared by the moderator and the connector. Call only inside a board transaction."""

from datetime import timedelta
from typing import Annotated
from zoneinfo import ZoneInfo

from pydantic import StringConstraints

from ..core import Id, Request, Write, invalid, stale, unavailable

Snowflake = Annotated[str, StringConstraints(pattern=r"^[1-9][0-9]{0,19}$")]


class Destination(Request):
    guild_id: Snowflake
    channel_id: Snowflake


class Change(Write, Destination):
    pass


class Reviewing(Change):
    lease_id: Id


def connection(c, a, *, bridge=False, lease=False):
    row = c.one(
        """SELECT d.*,g.actor_id AS moderator_id FROM discord_connections d
              JOIN grants g ON g.grant_id=d.moderator_grant AND g.project_id=d.project_id
              JOIN grants b ON b.grant_id=d.connector_grant AND b.project_id=d.project_id
              WHERE d.project_id=%s AND d.channel_id=%s AND d.guild_id=%s AND d.enabled
              AND g.revoked_at IS NULL AND b.revoked_at IS NULL
              AND least(g.expires_at,b.expires_at)>%s""",
        a.channel_id,
        a.guild_id,
        c.now,
    )
    if c.actor["grant_id"] != row["connector_grant" if bridge else "moderator_grant"]:
        raise unavailable()
    if lease and (
        row["review_lease"] != a.lease_id or not row["review_until"] or row["review_until"] <= c.now
    ):
        raise stale()
    return row


def assigned(c):
    """Find the one conversation whose live grant permits this limited governance view."""
    dest = c.one(
        """SELECT channel_id,guild_id FROM discord_connections WHERE project_id=%s
                   AND moderator_grant=%s""",
        c.actor["grant_id"],
    )
    return connection(c, Destination(project_id=c.project_id, **dest))


def related_request(c, request_id):
    d = assigned(c)
    row = c.one(
        """SELECT e.request_id,e.task_id,e.minutes,e.expires_at,e.approved,e.project_revision,
             e.task_version,e.terms_revision FROM extensions e JOIN discord_messages m
             USING(project_id,request_id) WHERE e.project_id=%s AND m.channel_id=%s
             AND e.request_id=%s AND NOT m.deleted""",
        d["channel_id"],
        request_id,
    )
    visible(c, d, row["task_id"])
    return row


def sources(c, d):
    return [d["thread_id"]] + [
        r["thread_id"]
        for r in c.all(
            "SELECT thread_id FROM discord_sources WHERE project_id=%s AND channel_id=%s",
            d["channel_id"],
        )
    ]


def visible(c, d, task_id):
    row = c.task(task_id)
    if row["thread_id"] not in sources(c, d):
        raise unavailable()
    return row


def message(c, d, message_id, revision=None):
    row = c.one(
        """SELECT * FROM discord_messages WHERE project_id=%s AND channel_id=%s
        AND message_id=%s AND NOT deleted""",
        d["channel_id"],
        message_id,
    )
    if revision is not None and row["revision"] != revision:
        raise stale()
    return row


def local(c, d):
    return c.now.astimezone(ZoneInfo(d["zone"]))


def quiet(c, d):
    left, right = d["quiet_start"], d["quiet_end"]
    now = local(c, d).time()
    return left is not None and (
        left <= now < right if left < right else now >= left or now < right
    )


def available(c):
    return c.project["starts_at"] <= c.now < c.project["ends_at"] and not c.holds()


def lead(c, d, *, alternate=False, permission="lead", task_id=None, amount=0):
    recipients = [d["lead_id"], d["alternate_id"]]
    if alternate:
        recipients.reverse()
    for candidate in recipients:
        if not candidate:
            continue
        if amount or permission == "expert":
            if c.execute(
                """SELECT 1 FROM participants WHERE project_id=%s AND actor_id=%s AND operator_id=%s""",
                d["moderator_id"],
                candidate,
            ).fetchone():
                continue
            if task_id:
                from ..core import Context
                from ..review import uninvolved

                delegate = Context(c.conn, c.project, {"operator_id": candidate})
                if not uninvolved(delegate, task_id):
                    continue
        found = c.execute(
            """SELECT p.name,p.actor_id FROM participants p JOIN grants g
            USING(project_id,actor_id) WHERE p.project_id=%s AND p.actor_id=%s AND p.kind='human'
            AND %s=ANY(g.permissions) AND revoked_at IS NULL AND g.expires_at>%s
            AND g.per_request>=%s AND g.per_investigation>=%s""",
            candidate,
            permission,
            c.now,
            amount,
            amount,
        ).fetchone()
        if found:
            return found
    return None


def enqueue(c, d, kind, key, *, source=None, task_id=None, event=None, urgent=False):
    """Keep references in the queue. Resolve the evidence again at delivery."""
    c.execute(
        """INSERT INTO discord_deliveries
        (project_id,channel_id,kind,dedup_key,message_id,source_revision,task_id,event_number,urgent)
        VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s) ON CONFLICT (project_id,channel_id,dedup_key) DO NOTHING""",
        d["channel_id"],
        kind,
        key,
        source and source["message_id"],
        source and source["revision"],
        task_id,
        event,
        urgent,
    )


def promise(c, d, source, task_id, watch, due=None):
    if due is not None and due <= c.now:
        raise invalid("Choose a future time to check back.")
    c.execute(
        """INSERT INTO discord_promises
              (project_id,channel_id,message_id,task_id,watch,due_at) VALUES (%s,%s,%s,%s,%s,%s)
              ON CONFLICT (project_id,channel_id,message_id) DO UPDATE SET task_id=excluded.task_id,
              watch=excluded.watch, due_at=excluded.due_at, delivered_at=NULL,withdrawn_at=NULL,withdrawal_reason=NULL""",
        d["channel_id"],
        source["message_id"],
        task_id,
        watch,
        due or c.now + timedelta(hours=6),
    )


def clean(value, size=320):
    """Keep a short excerpt with no markup that could masquerade as another message."""
    import re

    text = " ".join((value or "").split())
    text = re.sub(r"<(?:@|#|/)[^>]*>", "[mention]", text).replace("@", "＠")
    text = re.sub(r"([*~`\[\]<>|\\])", r"\\\1", text)
    return text[: size - 1] + "…" if len(text) > size else text
