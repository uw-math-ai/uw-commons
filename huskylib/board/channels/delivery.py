"""Lease one outgoing message. Resolve uncertain sends against Discord before any retry."""

from datetime import timedelta
from typing import Literal
from uuid import uuid4

from ..core import Context, Id, invalid, operation, stale
from .answers import answer
from .common import Change, Destination, Snowflake, connection, quiet, visible

LEASE = timedelta(seconds=60)


def candidate(c, d):
    current = c.execute(
        """SELECT * FROM discord_deliveries WHERE project_id=%s AND channel_id=%s
                      AND state='sending'""",
        d["channel_id"],
    ).fetchone()
    if current:
        if current["lease_until"] > c.now:
            return None
        return current
    return c.execute(
        """SELECT * FROM discord_deliveries WHERE project_id=%s AND channel_id=%s
        AND ((state='uncertain' AND NOT verifying) OR (state='planned' AND (%s OR (urgent AND %s))))
        ORDER BY (state='uncertain') DESC,urgent DESC,created_at LIMIT 1""",
        d["channel_id"],
        not quiet(c, d),
        d["interrupt_quiet"],
    ).fetchone()


@operation(Destination, "bridge")
def pending_delivery(c: Context, a: Destination):
    """Check for due messages without creating a receipt on every idle poll."""
    d = connection(c, a, bridge=True)
    return {"due": bool(candidate(c, d))}


@operation(Change, "bridge")
def claim_delivery(c: Context, a: Change):
    """Lease one send or one history search. A lost lease never permits a second send."""
    d = connection(c, a, bridge=True)
    row = candidate(c, d)
    if not row:
        return {"status": "idle"}
    if row["state"] == "sending" and row["verifying"]:
        settle(c, d, row, "uncertain")
        return {"status": "unresolved"}
    verifying = row["state"] != "planned"
    lease = uuid4()
    c.conn.execute(
        """UPDATE discord_deliveries SET state='sending',lease_id=%s,lease_until=%s,
        verifying=%s WHERE project_id=%s AND channel_id=%s AND delivery_id=%s""",
        (lease, c.now + LEASE, verifying, c.project_id, a.channel_id, row["delivery_id"]),
    )
    source = origin(c, d, row)
    return {
        "status": "verify" if verifying else "send",
        "lease_id": lease,
        "delivery_id": row["delivery_id"],
        "message_id": row["message_id"],
        "changed_at": source and source["changed_at"],
    }


class Delivery(Destination):
    delivery_id: Id
    lease_id: Id


def leased(c, d, a):
    row = c.one(
        """SELECT * FROM discord_deliveries WHERE project_id=%s AND channel_id=%s
            AND delivery_id=%s AND state='sending'""",
        d["channel_id"],
        a.delivery_id,
    )
    if row["lease_id"] != a.lease_id or row["lease_until"] <= c.now:
        raise stale()
    return row


def origin(c, d, row):
    if row["message_id"]:
        return c.execute(
            """SELECT * FROM discord_messages WHERE project_id=%s AND channel_id=%s
            AND message_id=%s AND NOT deleted AND revision=%s AND handled""",
            d["channel_id"],
            row["message_id"],
            row["source_revision"],
        ).fetchone()
    return None


def marker(delivery_id):
    # Discord keeps nonces for a few minutes. A visible reference also survives an outage.
    return delivery_id.hex[:24]


@operation(Delivery, "bridge")
def prepare_delivery(c: Context, a: Delivery):
    """Reread the message, terms, audience, evidence and quiet hours just before delivery."""
    d = connection(c, a, bridge=True)
    row = leased(c, d, a)
    token = marker(a.delivery_id)
    if row["verifying"]:
        return {"status": "verify", "marker": token}
    source = origin(c, d, row)
    if row["message_id"] and not source:
        return {"status": "superseded"}
    if quiet(c, d) and not (row["urgent"] and d["interrupt_quiet"]):
        return {"status": "defer"}
    task = visible(c, d, row["task_id"]) if row["task_id"] else None
    body = answer(c, d, row, source, task)
    if not body:
        return {"status": "superseded"}
    if d["history_gap"]:
        body = (
            "I’m missing part of the channel history. Please correct me here if I missed a change.\n\n"
            + body
        )
    thread = task["thread_id"] if task else d["thread_id"]
    suffix = (
        f"[Open the board](<{d['public_url'].rstrip('/')}/#thread={thread}&reply={token}>)"
        if d["public_url"]
        else f"UW Commons · `{token}`"
    )
    # Discord limits message length. Keep the source link and the recovery reference intact.
    limit = 1998 - len(suffix)
    if len(body) > limit:
        body = body[: limit - 1].rstrip() + "…"
    return {
        "status": "send",
        "text": body + "\n\n" + suffix,
        "marker": token,
        "reply_to": row["message_id"],
        "changed_at": source and source["changed_at"],
    }


def settle(c, d, row, state, discord_id=None):
    """Only the promised result arriving for this revision fulfills a commitment."""
    confirmed = state == "confirmed"
    source = origin(c, d, row)
    summary = None
    if confirmed and (not row["message_id"] or source):
        # Save the role of the reply and references. Future answers use fresh board facts.
        summary = {
            "status": "Shared the latest board evidence.",
            "result": "Reported the requested result.",
            "progress": "Reported a delay and promised another check.",
            "follow": "Promised a follow-up.",
            "recruited": "Asked for volunteers on the board.",
            "clarify": "Asked which work to check.",
        }.get(row["kind"], row["kind"])
    c.conn.execute(
        """UPDATE discord_deliveries SET state=%s,discord_id=%s,confirmed_at=%s,sent_summary=%s,
        lease_id=NULL,lease_until=NULL,verifying=%s WHERE project_id=%s AND channel_id=%s AND delivery_id=%s""",
        (
            state,
            discord_id,
            c.now if confirmed else None,
            summary,
            state == "uncertain" and row["verifying"],
            c.project_id,
            d["channel_id"],
            row["delivery_id"],
        ),
    )
    if not confirmed or not source or row["kind"] not in ("result", "progress"):
        return
    if row["kind"] == "result":
        c.execute(
            """UPDATE discord_promises SET delivered_at=clock_timestamp() WHERE project_id=%s
            AND channel_id=%s AND message_id=%s AND withdrawn_at IS NULL AND delivered_at IS NULL""",
            d["channel_id"],
            row["message_id"],
        )
    else:
        c.execute(
            """UPDATE discord_promises SET due_at=clock_timestamp()+interval '6 hours'
            WHERE project_id=%s AND channel_id=%s AND message_id=%s AND withdrawn_at IS NULL
            AND delivered_at IS NULL""",
            d["channel_id"],
            row["message_id"],
        )


class Report(Change, Delivery):
    outcome: Literal["confirmed", "uncertain", "superseded", "failed", "defer"]
    discord_id: Snowflake | None = None


@operation(Report, "bridge")
def report_delivery(c: Context, a: Report):
    """Record Discord's message ID or leave an unresolved send for inspection."""
    d = connection(c, a, bridge=True)
    row = leased(c, d, a)
    if (a.outcome == "confirmed") != (a.discord_id is not None):
        raise invalid("A confirmed Discord post needs its message ID.")
    if row["verifying"] and a.outcome not in ("confirmed", "uncertain"):
        raise invalid("An inconclusive history search needs an operator.")
    if a.outcome == "defer" and (not quiet(c, d) or (row["urgent"] and d["interrupt_quiet"])):
        raise invalid("The channel is outside quiet hours.")
    state = "planned" if a.outcome == "defer" else a.outcome
    settle(c, d, row, state, a.discord_id)
    return {"status": state}
