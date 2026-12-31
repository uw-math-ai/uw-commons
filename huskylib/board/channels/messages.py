"""Ingest ordinary messages once. Edits replace the request. Deletion leaves a tombstone."""

import re
from datetime import timedelta
from typing import Literal

from pydantic import Field

from moderator.intent import urgent

from ..core import Context, Label, UtcTime, operation, unavailable
from ..discussion import Post, post
from .common import Change, Destination, Snowflake, connection


@operation(Destination, "bridge")
def get_channel_position(c: Context, a: Destination):
    """Read the last complete Discord history scan and the time this connection began."""
    d = connection(c, a, bridge=True)
    tracked = c.all(
        """WITH recent AS (SELECT message_id FROM discord_messages
        WHERE project_id=%s AND channel_id=%s AND NOT deleted AND excerpt IS NOT NULL
        ORDER BY revision DESC LIMIT 30)
        SELECT m.message_id,m.changed_at FROM discord_messages m JOIN recent USING(message_id)
        WHERE m.project_id=%s AND m.channel_id=%s UNION SELECT message_id,changed_at FROM discord_messages m
        WHERE m.project_id=%s AND m.channel_id=%s AND NOT m.deleted AND
        (NOT handled OR m.owns_task OR m.intent IN ('narrow','ruling','governance','extension') OR EXISTS (SELECT 1 FROM discord_promises p WHERE p.project_id=m.project_id
        AND p.channel_id=m.channel_id AND p.message_id=m.message_id AND p.delivered_at IS NULL
        AND p.withdrawn_at IS NULL))""",
        a.channel_id,
        c.project_id,
        a.channel_id,
        c.project_id,
        a.channel_id,
    )
    return {
        "created_at": d["created_at"],
        "through": d["synced_through"],
        "tracked": {m["message_id"]: m["changed_at"] for m in tracked},
        "history_gap": d["history_gap"],
        "verified_at": d["verified_at"],
    }


class Scan(Change):
    through: Snowflake | None = None
    gap: bool = False


@operation(Scan, "bridge")
def record_history_scan(c: Context, a: Scan):
    """Advance only after a complete scan. Keep any known interruption visible."""
    d = connection(c, a, bridge=True)
    after = d["synced_through"]
    if not a.gap and a.through and int(a.through) > int(after or 0):
        after = a.through
    c.conn.execute(
        """UPDATE discord_connections SET synced_through=%s, history_gap=%s,verified_at=%s
                   WHERE project_id=%s AND channel_id=%s""",
        (after, a.gap, c.now, c.project_id, a.channel_id),
    )
    return {"history_gap": a.gap}


class Incoming(Change):
    message_id: Snowflake
    event: Literal["create", "edit", "delete"]
    author_type: Literal["human", "bot", "webhook", "system"]
    author_id: Snowflake | None = None
    author_name: Label | None = None
    reply_to: Snowflake | None = None
    changed_at: UtcTime
    text: str = Field(default="", max_length=8000)
    direct: bool = False


def readable(text):
    # Only the person's own text can give a direction. No quoted block, code,
    # attachment, forwarded message, or automatically generated embed is an instruction.
    text = re.sub(r"```[\s\S]*?(?:```|$)", "", text)
    lines = []
    for line in text.splitlines():
        if line.lstrip().startswith(">>>"):
            break
        if line.lstrip().startswith(">"):
            continue
        lines.append(line)
    return "\n".join(lines).strip().replace("\x00", "")


def withdraw(c, d, old, deleted):
    """Invalidate unfinished actions without reversing a signed disposition."""
    mid = old["message_id"]
    channel = d["channel_id"]
    c.execute(
        """UPDATE discord_promises SET withdrawn_at=clock_timestamp(),withdrawal_reason='The original message changed.'
              WHERE project_id=%s AND channel_id=%s AND message_id=%s AND delivered_at IS NULL""",
        channel,
        mid,
    )
    c.execute(
        """UPDATE discord_deliveries SET sent_summary=NULL,
              state=CASE WHEN state='planned' THEN 'superseded' ELSE state END
              WHERE project_id=%s AND channel_id=%s AND message_id=%s""",
        channel,
        mid,
    )
    if old["request_id"]:
        c.execute(
            """UPDATE extensions e SET expires_at=least(expires_at,clock_timestamp()),
                  purpose='Request withdrawn',evidence='The source changed.'
                  WHERE project_id=%s AND request_id=%s AND approved IS NULL AND NOT EXISTS (
                    SELECT 1 FROM discord_messages other WHERE other.project_id=e.project_id
                    AND other.request_id=e.request_id AND NOT other.deleted
                    AND (other.message_id<>%s OR other.channel_id<>%s))""",
            old["request_id"],
            mid,
            channel,
        )
    if old["question_id"]:
        c.execute(
            """INSERT INTO withdrawn_questions SELECT project_id,question_id FROM questions
            WHERE project_id=%s AND question_id=%s AND revision=0 ON CONFLICT DO NOTHING""",
            old["question_id"],
        )
        c.execute(
            """UPDATE questions SET question='This request has been withdrawn.',
                  alternatives='The source changed.',evidence='Review the current discussion.'
                  WHERE project_id=%s AND question_id=%s AND revision=0""",
            old["question_id"],
        )
    if old["post_id"]:
        c.execute(
            """UPDATE posts SET body='The author withdrew or revised this direction on Discord.'
                  WHERE project_id=%s AND thread_id=%s AND post_id=%s AND author_id=%s""",
            d["thread_id"],
            old["post_id"],
            d["moderator_id"],
        )
    if old["intent"] == "narrow" and old["task_id"]:
        from .directions import update_limits

        update_limits(c, d, c.task(old["task_id"]), exclude=mid)
    if not old["owns_task"] or not old["task_id"]:
        return
    task = c.task(old["task_id"])
    if task["requester_id"] != d["moderator_id"] or task["thread_id"] != d["thread_id"]:
        raise unavailable()
    key = task["task_id"]
    c.execute(
        """UPDATE calls SET closed_at=coalesce(closed_at,clock_timestamp()),
              message='The original request changed.' WHERE project_id=%s AND task_id=%s
              AND author_id=%s""",
        key,
        d["moderator_id"],
    )
    c.execute(
        """UPDATE investigations SET question='Withdrawn Discord request'
              WHERE project_id=%s AND investigation_id=%s""",
        task["investigation_id"],
    )
    c.execute(
        """UPDATE tasks SET goal='Withdrawn Discord request',
              leave_to_requester='Stop here and wait for the updated request.'
              WHERE project_id=%s AND task_id=%s""",
        key,
    )
    if task["state"] not in ("accepted", "canceled"):
        c.execute(
            """UPDATE attempts SET inputs_changed=true WHERE project_id=%s
                  AND task_id=%s AND outcome IS NULL""",
            key,
        )
        c.execute(
            """UPDATE jobs SET state='stopping' WHERE project_id=%s AND task_id=%s
                  AND state IN ('authorized','running')""",
            key,
        )
        c.execute(
            """UPDATE submissions SET disposition='superseded',reason='The requester changed the scope.'
                  WHERE project_id=%s AND task_id=%s AND disposition IS NULL""",
            key,
        )
        c.execute(
            """UPDATE tasks SET terms_revision=terms_revision+1
                  WHERE project_id=%s AND task_id=%s""",
            key,
        )
        c.set_state(key, "claimed" if task["state"] == "claimed" else "blocked")
    c.event("direction_withdrawn" if deleted else "direction_edited", key, d["thread_id"])
    # This is a board warning, under the relay's identity, never a grant of authority.
    context = Context(c.conn, c.project, {**c.actor, "actor_id": d["moderator_id"]})
    post(
        context,
        Post(
            project_id=c.project_id,
            operation_id="changed",
            thread_id=d["thread_id"],
            body="The requester changed or removed the Discord message. Pause work on that request and check the latest terms. Previous human decisions stand.",
        ),
    )


@operation(Incoming, "bridge")
def record_channel_event(c: Context, a: Incoming):
    """Record one human message, edit or deletion for the assigned Discord conversation."""
    d = connection(c, a, bridge=True)
    if (
        a.author_type != "human"
        or c.execute(
            """SELECT 1 FROM discord_deliveries WHERE project_id=%s
        AND channel_id=%s AND discord_id=%s""",
            a.channel_id,
            a.message_id,
        ).fetchone()
    ):
        return {"status": "ignored"}
    deleted = a.event == "delete"
    text = readable(a.text)
    old = c.execute(
        """SELECT * FROM discord_messages WHERE project_id=%s AND channel_id=%s
                  AND message_id=%s""",
        a.channel_id,
        a.message_id,
    ).fetchone()
    if old and (old["deleted"] or (not deleted and a.changed_at <= old["changed_at"])):
        return {"status": "ignored"}
    if not deleted and (
        not a.author_id or (old and old["author_id"] and old["author_id"] != a.author_id)
    ):
        raise unavailable()
    if not deleted and not text and not old:
        return {"status": "ignored"}
    if old:
        withdraw(c, d, old, deleted)
    rev = d["revision"] + 1
    # Historical context predating configuration never starts work.
    passive = deleted or not text or a.changed_at < d["created_at"]
    c.execute(
        """INSERT INTO discord_messages(project_id,channel_id,message_id,author_id,author_name,
        reply_to,changed_at,revision,excerpt,shortened,deleted,handled,urgent)
        VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s)
        ON CONFLICT (project_id,channel_id,message_id) DO UPDATE SET
        author_id=excluded.author_id,author_name=excluded.author_name,reply_to=excluded.reply_to,
        changed_at=excluded.changed_at,revision=excluded.revision,excerpt=excluded.excerpt,
        shortened=excluded.shortened,deleted=excluded.deleted,handled=excluded.handled,
        intent=NULL,request_id=NULL,question_id=NULL,post_id=NULL,original_limit=NULL,urgent=excluded.urgent""",
        a.channel_id,
        a.message_id,
        None if deleted else a.author_id,
        None if deleted else a.author_name,
        None if deleted else a.reply_to,
        a.changed_at,
        rev,
        None if deleted or not text else text[:1500],
        len(text) > 1500,
        deleted,
        passive,
        urgent(text),
    )
    first = d["first_waiting"]
    due = d["due_at"]
    if not passive:
        first = first or c.now
        immediate = (
            a.direct
            or urgent(text)
            or a.reply_to
            or old
            or re.search(
                r"(?i)\b(please|stop|urgent|danger|wrong|correction|help|pause|warning)\b|\?\s*$",
                text,
            )
        )
        if immediate or (due and due <= c.now):
            due = c.now
        else:
            due = min(first + timedelta(seconds=20), c.now + timedelta(seconds=5))
    c.conn.execute(
        """UPDATE discord_connections SET revision=%s,first_waiting=%s,due_at=%s
        WHERE project_id=%s AND channel_id=%s""",
        (rev, first, due, c.project_id, a.channel_id),
    )
    return {"status": "deleted" if deleted else "recorded", "revision": rev}
