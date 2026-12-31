"""Only an authorized human can convert a Discord proposal into a project decision."""

import re
from datetime import timedelta
from typing import Literal

from .. import resources
from ..core import Context, Id, Text, UtcTime, Write, invalid, operation, stale
from .common import enqueue, message, visible


def propose(c, d, m, task):
    text = m["excerpt"]
    if re.search(
        r"(?i)\bstop (all |the |current |running |our |project |lab )*(jobs|work|runs|launches|project|workers|swarm)\b",
        text,
    ):
        action = "stop"
    elif re.search(
        r"(?i)\bpause (all |new |the |our |project )*(work|launches|project|jobs|runs|swarm)\b",
        text,
    ):
        action = "pause"
    elif task and re.search(r"(?i)\bprioriti[sz]e|\bpriority\b", text):
        action = "priority"
    else:
        # Appointments and changes to a project's total allocation remain manual in the pilot.
        action = "refer"
    c.execute(
        """INSERT INTO discord_proposals (project_id,channel_id,message_id,source_revision,
              action,task_id,task_version,project_revision,expires_at)
              VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s)""",
        d["channel_id"],
        m["message_id"],
        m["revision"],
        action,
        task and task["task_id"],
        task and task["state_version"],
        c.project["revision"],
        min(c.now + timedelta(days=1), c.project["ends_at"]),
    )


def proposals(c, thread_id):
    return c.conn.execute(
        """SELECT p.proposal_id,p.action,p.task_id,p.expires_at,p.project_revision,p.task_version,
        p.decision,p.reason,p.decided_at,u.name AS decided_by,m.author_name,m.excerpt,
        (p.decision IS NULL AND p.expires_at>%s AND p.project_revision=%s
         AND (p.task_id IS NULL OR p.task_version=t.state_version)) AS current
        FROM discord_proposals p JOIN discord_connections d USING(project_id,channel_id)
        JOIN discord_messages m USING(project_id,channel_id,message_id)
        LEFT JOIN participants u ON u.project_id=p.project_id AND u.actor_id=p.decided_by
        LEFT JOIN tasks t ON p.project_id=t.project_id AND t.task_id=p.task_id
        WHERE d.project_id=%s AND d.thread_id=%s AND m.revision=p.source_revision AND NOT m.deleted
        AND d.enabled ORDER BY p.expires_at DESC""",
        (c.now, c.project["revision"], c.project_id, thread_id),
    ).fetchall()


class Resolution(Write):
    proposal_id: Id
    action: Literal["stop", "pause", "priority", "refer"]
    decision: Literal["approve", "decline", "refer"]
    reason: Text
    review_at: UtcTime | None = None


@operation(Resolution, "lead")
def resolve_direction(c: Context, a: Resolution):
    """Confirm the exact proposal shown to a human lead, decline it, or refer it for a separate decision."""
    from .directions import Priority, board_post, prioritize_task

    row = c.one(
        """SELECT * FROM discord_proposals WHERE project_id=%s AND proposal_id=%s""", a.proposal_id
    )
    d = c.one(
        """SELECT * FROM discord_connections WHERE project_id=%s AND channel_id=%s AND enabled""",
        row["channel_id"],
    )
    m = message(c, d, row["message_id"], row["source_revision"])
    if (
        row["decision"]
        or row["action"] != a.action
        or row["expires_at"] <= c.now
        or row["project_revision"] != c.project["revision"]
    ):
        raise stale()
    if row["task_id"] and visible(c, d, row["task_id"])["state_version"] != row["task_version"]:
        raise stale()
    shared = {"project_id": c.project_id, "operation_id": a.operation_id, "reason": a.reason}
    if a.decision == "approve":
        if a.action in ("pause", "stop"):
            resources.place_hold(
                c,
                resources.Hold(**shared, action=a.action, project_revision=row["project_revision"]),
            )
        elif a.action == "priority" and a.review_at:
            prioritize_task(
                c,
                Priority(
                    **shared,
                    task_id=row["task_id"],
                    state_version=row["task_version"],
                    review_at=a.review_at,
                ),
            )
        else:
            raise invalid("Set a time to check this priority or refer the request to leadership.")
    c.conn.execute(
        """UPDATE discord_proposals SET decision=%s,reason=%s,decided_by=%s,decided_at=%s
        WHERE project_id=%s AND proposal_id=%s""",
        (a.decision, a.reason, c.actor_id, c.now, c.project_id, a.proposal_id),
    )
    board_post(
        c,
        d["thread_id"],
        decision_text(
            {**row, "decision": a.decision, "decided_by": c.actor["name"], "reason": a.reason}
        ),
    )
    enqueue(
        c,
        d,
        "proposal_outcome",
        f"decision/{a.proposal_id}",
        source=m,
        task_id=row["task_id"],
        urgent=a.action == "stop",
    )
    return {"proposal_id": a.proposal_id, "decision": a.decision, "decided_at": c.now}


def decision_text(row):
    name = row["decided_by"]
    if row["decision"] == "refer":
        result = f"{name} referred this request to leadership. It still needs a decision."
    elif row["decision"] == "decline":
        result = f"{name} declined the request."
    else:
        result = (
            name
            + {
                "stop": " stopped new work and requested cancellation of active jobs. The hosts must confirm each stop.",
                "pause": " paused new work. Existing jobs may finish within their limits.",
                "priority": " made this task a priority and scheduled a check.",
            }[row["action"]]
        )
    return f"{result} {row['reason'][:500]}"
