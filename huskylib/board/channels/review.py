"""Durable check times, promises and interventions. No external calls in these transactions."""

from datetime import datetime, timedelta
from typing import Literal
from uuid import uuid4

from ..core import Context, Id, Request, operation
from .common import (
    Change,
    Destination,
    Reviewing,
    available,
    clean,
    connection,
    enqueue,
    lead,
    local,
    quiet,
    sources,
)
from .directions import board_post, recruit
from .memory import changes

MINUTE = timedelta(minutes=1)
ROUTINE = timedelta(minutes=15)
PROJECT = timedelta(hours=6)


def digest_due(c, d):
    now = local(c, d)
    return (
        d["digest_at"]
        and now.weekday() < 5
        and now.time() >= d["digest_at"]
        and d["last_digest"] != now.date()
        and not quiet(c, d)
    )


def urgent_pending(c, d):
    return bool(
        c.execute(
            """SELECT 1 FROM discord_messages WHERE project_id=%s AND channel_id=%s
                 AND NOT handled AND urgent LIMIT 1""",
            d["channel_id"],
        ).fetchone()
    )


def ready(c, d):
    if d["review_until"] and d["review_until"] > c.now:
        return False
    if min(d["check_at"], d["review_at"]) <= c.now or digest_due(c, d):
        return True
    if (
        d["due_at"]
        and d["due_at"] <= c.now
        and (not d["retry_at"] or d["retry_at"] <= c.now or urgent_pending(c, d))
    ):
        return True
    if c.execute(
        """SELECT 1 FROM discord_promises p WHERE p.project_id=%s
        AND p.channel_id=%s AND p.delivered_at IS NULL AND p.withdrawn_at IS NULL AND p.due_at<=%s
        AND NOT EXISTS (SELECT 1 FROM discord_deliveries x WHERE x.project_id=p.project_id
          AND x.channel_id=p.channel_id AND x.message_id=p.message_id AND x.kind IN ('progress','result')
          AND x.state IN ('planned','sending','failed','uncertain')) LIMIT 1""",
        d["channel_id"],
        c.now,
    ).fetchone():
        return True
    if needs_attention(c, d):
        return True
    return bool(
        c.execute(
            """SELECT 1 FROM events WHERE project_id=%s AND number>%s
        AND thread_id=ANY(%s) AND actor_id IS DISTINCT FROM %s
        AND (created_at<=%s OR kind IN ('accepted','returned','submitted','extension_approved',
        'extension_declined','ruling','correction','recheck_inputs','job_stopping','task_canceled','unblocked','significant_finding'))
        LIMIT 1""",
            d["board_cursor"],
            sources(c, d),
            d["moderator_id"],
            c.now - MINUTE,
        ).fetchone()
    )


@operation(Destination, "moderate")
def get_moderator_clock(c: Context, a: Destination):
    """Check the scheduler without consuming messages, posting, or calling a model."""
    d = connection(c, a)
    return {
        "due": ready(c, d),
        "now": c.now,
        "pending": bool(d["due_at"]),
        "retry_at": d["retry_at"],
    }


@operation(Change, "moderate")
def begin_moderator_review(c: Context, a: Change):
    """Take a short lease on a due review. An idle poll performs no inference."""
    d = connection(c, a)
    if not ready(c, d):
        return {"status": "idle"}
    lease = uuid4()
    until = min(c.now + timedelta(seconds=90), c.actor["expires_at"])
    c.conn.execute(
        """UPDATE discord_connections SET review_lease=%s,review_until=%s
        WHERE project_id=%s AND channel_id=%s""",
        (lease, until, c.project_id, a.channel_id),
    )
    interpret = bool(
        d["due_at"] and d["due_at"] <= c.now and (not d["retry_at"] or d["retry_at"] <= c.now)
    )
    return {
        "status": "ready",
        "lease_id": lease,
        "expires_at": until,
        "interpret": interpret or urgent_pending(c, d),
        "urgent_only": not interpret,
    }


@operation(Reviewing, "moderate")
def reserve_interpretation(c: Context, a: Reviewing):
    """Account for one model request before it leaves the service."""
    d = connection(c, a, lease=True)
    today = local(c, d).date()
    used = d["model_calls"] if d["model_day"] == today else 0
    if used >= d["model_calls_limit"]:
        return {"status": "exhausted"}
    c.conn.execute(
        """UPDATE discord_connections SET model_day=%s,model_calls=%s
        WHERE project_id=%s AND channel_id=%s""",
        (today, used + 1, c.project_id, a.channel_id),
    )
    return {"status": "reserved"}


def watch_state(c, row):
    """A promise is satisfied only on confirmed delivery of the promised event."""
    if row["watch"] == "extension":
        return (
            row["approved"] is not None
            or not row["request_until"]
            or row["request_until"] <= c.now
            or row["invalid"]
        )
    if row["watch"] == "ruling":
        return bool(row["ruling"])
    return (
        row["state"] in ("accepted", "canceled")
        or (row["watch"] == "submission" and row["state"] == "in_review")
        or (row["state"] == "open" and row["returned"])
    )


def watches(c, d):
    return c.all(
        """SELECT p.*,m.revision,t.state,t.state_version,e.approved,e.expires_at AS request_until,
        (e.project_revision<>proj.revision OR e.task_version<>t.state_version) AS invalid,
        q.revision AS ruling,
        (SELECT s.disposition='returned' FROM submissions s WHERE s.project_id=p.project_id
          AND s.task_id=p.task_id ORDER BY s.submitted_at DESC LIMIT 1) AS returned
        FROM discord_promises p JOIN discord_messages m USING(project_id,channel_id,message_id)
        LEFT JOIN tasks t ON t.project_id=p.project_id AND t.task_id=p.task_id
        JOIN projects proj ON proj.project_id=p.project_id
        LEFT JOIN extensions e ON e.project_id=m.project_id AND e.request_id=m.request_id
        LEFT JOIN questions q ON q.project_id=m.project_id AND q.question_id=m.question_id
        WHERE p.project_id=%s AND p.channel_id=%s AND NOT m.deleted AND p.delivered_at IS NULL
        AND p.withdrawn_at IS NULL""",
        d["channel_id"],
    )


def follow_up(c, d):
    for row in watches(c, d):
        result = watch_state(c, row)
        if result or row["due_at"] <= c.now:
            if c.execute(
                """SELECT 1 FROM discord_deliveries WHERE project_id=%s AND channel_id=%s
                 AND message_id=%s AND source_revision=%s AND kind='result'
                 AND state IN ('planned','sending','uncertain','failed')""",
                d["channel_id"],
                row["message_id"],
                row["revision"],
            ).fetchone():
                continue
            kind = "result" if result else "progress"
            suffix = row["state_version"] if result else row["due_at"].isoformat()
            enqueue(
                c,
                d,
                kind,
                f"{kind}/{row['message_id']}/{row['revision']}/{suffix}",
                source=row,
                task_id=row["task_id"],
            )


def current_need(c, task):
    """Use the worker's promised time in preference to an earlier review time."""
    if task["state"] in ("accepted", "canceled", "in_review"):
        return None
    if task["job_id"] and (task["deadline"] <= c.now or task["job_state"] == "stopping"):
        return "host"
    if task["state"] == "claimed":
        if task["inputs_changed"]:
            return None
        if task["next_update"]:
            return "worker" if datetime.fromisoformat(task["next_update"]) <= c.now else None
        if (
            task["review_at"]
            and task["review_at"] <= c.now
            and (not task["checkpoint_at"] or task["checkpoint_at"] < task["review_at"])
        ):
            return "worker"
        return None
    if task["state"] == "blocked" and task["review_at"] and task["review_at"] <= c.now:
        return "decision"
    if task["state"] == "open":
        if task["review_at"] and task["review_at"] <= c.now:
            return "volunteer"
        if task["revisit_at"] and task["revisit_at"] <= c.now:
            return "unanswered"
    return None


def outstanding(c, d):
    return c.all(
        """SELECT t.task_id,t.thread_id,t.state,t.state_version,t.goal,p.review_at,
            a.attempt_id,a.inputs_changed,u.name,
            cp.at AS checkpoint_at,cp.sequence,cp.evidence->>'next_update_at' AS next_update,
            j.job_id,j.state AS job_state,j.deadline,ca.revisit_at,
            i.channel_id AS assigned,i.revisit_at AS next_check,i.stage,i.evidence_key,i.reason
        FROM tasks t LEFT JOIN moderator_priorities p USING(project_id,task_id)
        LEFT JOIN attempts a ON t.project_id=a.project_id AND t.task_id=a.task_id AND a.outcome IS NULL
        LEFT JOIN participants u ON a.project_id=u.project_id AND a.actor_id=u.actor_id
        LEFT JOIN LATERAL (SELECT * FROM checkpoints cp WHERE cp.project_id=a.project_id
            AND cp.attempt_id=a.attempt_id ORDER BY sequence DESC LIMIT 1) cp ON true
        LEFT JOIN jobs j ON j.project_id=t.project_id AND j.task_id=t.task_id
            AND j.state IN ('running','authorized','stopping')
        LEFT JOIN LATERAL (SELECT min(revisit_at) AS revisit_at FROM calls ca
            WHERE ca.project_id=t.project_id AND ca.task_id=t.task_id AND ca.closed_at IS NULL) ca ON true
        LEFT JOIN moderator_interventions i ON i.project_id=t.project_id AND i.task_id=t.task_id
            AND i.closed_at IS NULL
        WHERE t.project_id=%s AND t.thread_id=ANY(%s)
        AND (i.task_id IS NOT NULL OR t.state IN ('open','blocked','claimed'))""",
        sources(c, d),
    )


def evidence_key(task):
    return f"{task['state_version']}/{task['attempt_id']}/{task['sequence']}/{task['job_id']}"


def needs_attention(c, d):
    running = available(c)
    for task in outstanding(c, d):
        need = current_need(c, task)
        if task["assigned"]:
            if not need or task["evidence_key"] != evidence_key(task) or task["reason"] != need:
                return True
            if (
                task["assigned"] != d["channel_id"]
                or task["next_check"] > c.now
                or task["stage"] == "alternate"
            ):
                continue
        if need and (running or need == "host"):
            return True
    return False


def intervene(c, d):
    # The project lock and the primary key on task_id serialize a timer, a board event
    # and another moderator noticing the same obstacle.
    for task in outstanding(c, d):
        key = task["task_id"]
        current = task if task["assigned"] else None
        need = current_need(c, task)
        evidence = evidence_key(task)
        if current and (
            not need or current["evidence_key"] != evidence or current["reason"] != need
        ):
            c.execute(
                """UPDATE moderator_interventions SET closed_at=clock_timestamp()
                       WHERE project_id=%s AND task_id=%s""",
                key,
            )
            c.execute(
                """UPDATE discord_deliveries SET state='superseded' WHERE project_id=%s
                       AND task_id=%s AND kind='escalate' AND state='planned'""",
                key,
            )
            current = None
        if not need or (not available(c) and need != "host"):
            continue
        if current and (current["next_check"] > c.now or current["stage"] == "alternate"):
            continue
        if current and current["assigned"] != d["channel_id"]:
            continue
        wait = timedelta(hours=2) if task["review_at"] else PROJECT
        call = None
        origin = c.execute(
            """SELECT post_id FROM discord_messages WHERE project_id=%s AND
            channel_id=%s AND task_id=%s AND owns_task AND NOT deleted AND handled AND post_id IS NOT NULL""",
            d["channel_id"],
            key,
        ).fetchone()
        subject = "this request" if origin else f"“{clean(task['goal'], 140)}”"
        if not current and need == "worker":
            stage = "asked"
            body = (
                f"{task['name']}, the team is waiting for an update on {subject}. "
                "Please post a checkpoint, a blocker, or a time to check back."
            )
        elif not current and need == "volunteer":
            stage = "recruited"
            call, _ = recruit(c, task, wait=wait)
            body = None
        else:
            stage = {"lead": "reminded", "reminded": "alternate"}.get(
                current and current["stage"], "lead"
            )
            who = lead(c, d, alternate=stage == "alternate")
            recipient = who["name"] if who else "Project leadership"
            action = {
                "host": "Confirm whether the host stopped. Further runs may duplicate a charge.",
                "decision": "Please resolve the missing prerequisite. The next task is blocked.",
                "worker": "Please check whether the worker can continue. The promised update is overdue.",
                "unanswered": "Please narrow the task or find a volunteer. The call has had no takers.",
                "volunteer": "Please find a volunteer or revise the scope. The priority is still unstaffed.",
            }[need]
            body = f"{recipient}, the team needs a decision on {subject}. {action}"
            if stage == "lead":
                enqueue(
                    c,
                    d,
                    "escalate",
                    f"escalate/{key}/{evidence}/{c.now.isoformat()}",
                    task_id=key,
                    urgent=need == "host",
                )
        if body:
            board_post(c, task["thread_id"], body, reply_to=origin and origin["post_id"])
        c.execute(
            """INSERT INTO moderator_interventions
            (project_id,task_id,channel_id,reason,stage,evidence_key,revisit_at,call_id)
            VALUES (%s,%s,%s,%s,%s,%s,%s,%s)
            ON CONFLICT (project_id,task_id) DO UPDATE SET stage=excluded.stage,
            reason=excluded.reason,evidence_key=excluded.evidence_key,channel_id=excluded.channel_id,
            revisit_at=excluded.revisit_at,call_id=excluded.call_id,closed_at=NULL""",
            key,
            d["channel_id"],
            need,
            stage,
            evidence,
            c.now + wait,
            call,
        )


def project_review(c, d):
    """Surface shared obstacles on the board once, without merging anyone's work."""
    if not available(c):
        return
    threads = sources(c, d)
    who = lead(c, d)
    name = who["name"] if who else "Project leadership"

    def note(row, reason, body):
        thread = row["thread_id"]
        key = reason + "/" + "/".join(str(k) for k in row["tasks"])
        if c.execute(
            """SELECT 1 FROM moderator_observations WHERE project_id=%s
                    AND thread_id=%s AND subject=%s""",
            thread,
            key,
        ).fetchone():
            return
        entry = board_post(c, thread, f"{name}, {body}")
        c.execute("INSERT INTO moderator_observations VALUES (%s,%s,%s,%s)", thread, key, entry)

    for row in c.all(
        """SELECT t.thread_id,array_agg(t.task_id ORDER BY t.task_id) AS tasks
              FROM tasks t WHERE t.project_id=%s AND t.thread_id=ANY(%s)
                AND t.state IN ('open','claimed','blocked')
              GROUP BY t.thread_id,lower(trim(t.goal)),lower(trim(t.leave_to_requester))
              HAVING count(*)>1""",
        threads,
    ):
        # Refer to the visible tasks without copying text that could later be withdrawn.
        note(
            row,
            "duplicate",
            "several open tasks in this discussion ask for the same work. "
            "Please check whether the requesters can share the evidence. I kept each agreement in place.",
        )
    for row in c.all(
        """SELECT t.thread_id,d.prerequisite_id,array_agg(t.task_id ORDER BY t.task_id) AS tasks
              FROM tasks t JOIN dependencies d USING(project_id,task_id)
              JOIN tasks p ON p.project_id=t.project_id AND p.task_id=d.prerequisite_id
              WHERE t.project_id=%s AND t.thread_id=ANY(%s) AND t.state='blocked'
                AND p.thread_id=t.thread_id AND p.state NOT IN ('accepted','canceled')
              GROUP BY t.thread_id,d.prerequisite_id HAVING count(*)>1""",
        threads,
    ):
        earlier = c.task(row["prerequisite_id"])
        if earlier["state"] == "open":
            recruit(c, earlier)
        note(
            row,
            "shared/" + str(row["prerequisite_id"]),
            "several tasks here need the same missing input. Please check the prerequisite before starting another comparison.",
        )


def process_board(c, d):
    tail = c.one("SELECT event_number FROM projects WHERE project_id=%s")["event_number"]
    events = changes(c, d, d["board_cursor"], 201)
    for event in events[:200]:
        number = event["number"]
        if (
            event["kind"] == "ruling"
            and c.execute(
                """SELECT 1 FROM discord_messages m
            JOIN discord_promises p USING(project_id,channel_id,message_id)
            WHERE m.project_id=%s AND m.channel_id=%s AND m.question_id=%s
              AND p.withdrawn_at IS NULL AND p.delivered_at IS NULL""",
                d["channel_id"],
                event["subject_id"],
            ).fetchone()
        ):
            continue
        if event["kind"] in ("correction", "ruling", "unblocked", "significant_finding"):
            enqueue(c, d, "change", f"board/{number}", event=number)
    if len(events) > 200:
        tail = events[199]["number"]
    follow_up(c, d)
    intervene(c, d)
    if d["review_at"] <= c.now:
        project_review(c, d)
    if digest_due(c, d):
        day = local(c, d).date()
        if changes(c, d, d["digest_cursor"], 1):
            enqueue(c, d, "digest", f"digest/{day}", event=tail)
        c.conn.execute(
            """UPDATE discord_connections SET last_digest=%s,digest_cursor=%s
            WHERE project_id=%s AND channel_id=%s""",
            (day, tail, c.project_id, d["channel_id"]),
        )
    return tail


def forget_chatter(c, d):
    # Limit incidental discussion to a day and at most 30 neighboring messages.
    # A minimal source marker prevents history scans from replaying old instructions.
    c.execute(
        """UPDATE discord_messages m SET excerpt=NULL,author_name=NULL,author_id=NULL,reply_to=NULL
        WHERE m.project_id=%s AND m.channel_id=%s AND m.handled AND NOT m.owns_task
        AND m.excerpt IS NOT NULL AND (m.intent='discussion' OR m.intent IS NULL)
        AND (m.changed_at<clock_timestamp()-interval '1 day' OR m.revision IN (
          SELECT x.revision FROM discord_messages x WHERE x.project_id=m.project_id
          AND x.channel_id=m.channel_id AND x.handled AND x.excerpt IS NOT NULL
          ORDER BY x.revision DESC OFFSET 30))""",
        d["channel_id"],
    )


class Finish(Reviewing):
    outcome: Literal["complete", "unavailable", "exhausted"] = "complete"


@operation(Finish, "moderate")
def finish_moderator_review(c: Context, a: Finish):
    """Commit interventions, promises and the cursor for board changes. Keep failed interpretations pending."""
    d = connection(c, a, lease=True)
    tail = process_board(c, d)
    forget_chatter(c, d)
    pending = c.one(
        """SELECT min(revision) AS earliest FROM discord_messages WHERE project_id=%s
                  AND channel_id=%s AND NOT handled""",
        a.channel_id,
    )["earliest"]
    processed = (pending - 1) if pending else d["revision"]
    due = d["due_at"] if pending else None
    retry = d["retry_at"] if pending else None
    failures = d["failures"] if pending else 0
    if pending and a.outcome != "complete":
        failures += 1
        retry = c.now + (
            ROUTINE
            if a.outcome == "exhausted"
            else timedelta(seconds=min(900, 15 * 2 ** min(failures, 6)))
        )
    check = c.now + ROUTINE if d["check_at"] <= c.now else d["check_at"]
    review = c.now + PROJECT if d["review_at"] <= c.now else d["review_at"]
    c.conn.execute(
        """UPDATE discord_connections SET processed_revision=%s,board_cursor=%s,
        review_lease=NULL,review_until=NULL,due_at=%s,first_waiting=%s,retry_at=%s,failures=%s,
        check_at=%s,review_at=%s WHERE project_id=%s AND channel_id=%s""",
        (
            processed,
            tail,
            due,
            d["first_waiting"] if pending else None,
            retry,
            failures,
            check,
            review,
            c.project_id,
            a.channel_id,
        ),
    )
    return {"status": "pending" if pending else "complete", "board_cursor": tail}


@operation(Request, "lead", moderator_view=True)
def get_governance_brief(c: Context, a: Request):
    """Show a human lead the project, or the assigned moderator its own pending actions."""
    if "moderate" in c.actor["permissions"]:
        from .common import assigned

        d = assigned(c)
        return {
            "interventions": c.all(
                """SELECT i.task_id,i.reason,i.stage,i.revisit_at
            FROM moderator_interventions i WHERE project_id=%s AND channel_id=%s AND closed_at IS NULL""",
                d["channel_id"],
            ),
            "requests": c.all(
                """SELECT DISTINCT e.request_id,e.task_id,e.expires_at FROM extensions e
            JOIN discord_messages m USING(project_id,request_id) WHERE e.project_id=%s AND m.channel_id=%s
            AND NOT m.deleted AND e.approved IS NULL AND e.expires_at>%s""",
                d["channel_id"],
                c.now,
            ),
        }
    return {
        "proposals": c.all(
            """SELECT d.thread_id,p.action FROM discord_proposals p
                JOIN discord_connections d USING(project_id,channel_id)
                JOIN discord_messages m USING(project_id,channel_id,message_id)
                LEFT JOIN tasks t ON p.project_id=t.project_id AND p.task_id=t.task_id
                WHERE p.project_id=%s AND d.enabled AND NOT m.deleted AND m.revision=p.source_revision
                AND p.decision IS NULL AND p.expires_at>%s AND p.project_revision=%s
                AND (p.task_id IS NULL OR t.state_version=p.task_version) ORDER BY p.expires_at""",
            c.now,
            c.project["revision"],
        ),
        "interventions": c.all("""SELECT i.task_id,i.reason,i.stage,i.revisit_at,t.thread_id,t.goal
                  FROM moderator_interventions i JOIN tasks t USING(project_id,task_id)
                  WHERE project_id=%s AND i.closed_at IS NULL ORDER BY i.revisit_at"""),
        "requests": c.all(
            """SELECT e.request_id,e.task_id,e.expires_at,t.thread_id
                FROM extensions e JOIN tasks t USING(project_id,task_id) WHERE project_id=%s
                AND e.approved IS NULL AND e.expires_at>%s AND e.project_revision=%s
                AND e.task_version=t.state_version""",
            c.now,
            c.project["revision"],
        ),
    }


class ChangeStatus(Request):
    request_id: Id


@operation(ChangeStatus, "lead", moderator_view=True)
def get_change_status(c: Context, a: ChangeStatus):
    """Read the recorded human decision about a request for runner time."""
    if "moderate" in c.actor["permissions"]:
        from .common import related_request

        return related_request(c, a.request_id)
    return c.one(
        """SELECT request_id,task_id,approved,decided_by,reason,expires_at
                    FROM extensions WHERE project_id=%s AND request_id=%s""",
        a.request_id,
    )
