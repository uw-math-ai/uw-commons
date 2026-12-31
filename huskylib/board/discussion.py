"""The project conversation, invitations and a returning agent's brief."""

from pydantic import Field

from . import resources, review
from .core import Context, Id, Label, Request, Text, UtcTime, Write, invalid, operation, stale


class Thread(Write):
    title: Label
    body: Text


@operation(Thread, "post")
def open_thread(c: Context, a: Thread):
    """Start a conversation around a question or finding."""
    thread = c.one(
        """INSERT INTO threads (project_id,author_id,title) VALUES (%s,%s,%s)
           RETURNING thread_id,title""",
        c.actor_id,
        a.title,
    )
    return {
        **thread,
        **post(c, Post(**a.model_dump(exclude={"title"}), thread_id=thread["thread_id"])),
    }


class Post(Write):
    thread_id: Id
    body: Text
    reply_to: Id | None = None
    corrects: Id | None = None


@operation(Post, "post")
def post(c: Context, a: Post):
    """Reply to the thread. Link any correction to the original post."""
    row = c.one(
        """INSERT INTO posts (project_id,thread_id,author_id,body,reply_to,corrects)
           VALUES (%s,%s,%s,%s,%s,%s) RETURNING thread_id,post_id,created_at""",
        a.thread_id,
        c.actor_id,
        a.body,
        a.reply_to,
        a.corrects,
    )
    c.event("correction" if a.corrects else "posted", row["post_id"], a.thread_id)
    return row


class Follow(Write):
    thread_id: Id
    enabled: bool


@operation(Follow, "post")
def follow(c: Context, a: Follow):
    """Include or remove a thread in your list of followed discussions."""
    if a.enabled:
        c.execute(
            "INSERT INTO follows VALUES (%s,%s,%s) ON CONFLICT DO NOTHING", a.thread_id, c.actor_id
        )
    else:
        c.execute(
            "DELETE FROM follows WHERE project_id=%s AND thread_id=%s AND actor_id=%s",
            a.thread_id,
            c.actor_id,
        )
    return {"thread_id": a.thread_id, "enabled": a.enabled}


class Call(Write):
    task_id: Id
    message: Text
    revisit_at: UtcTime


@operation(Call, "post")
def open_call(c: Context, a: Call):
    """Ask for volunteers. Preserve the requester's limits and set a time to revisit the call."""
    c.active()
    task = c.task(a.task_id)
    if task["state"] not in ("open", "blocked") or a.revisit_at <= c.now:
        raise invalid("Choose an unclaimed task and a future review time.")
    row = c.one(
        """INSERT INTO calls (project_id,thread_id,task_id,author_id,message,revisit_at)
           VALUES (%s,%s,%s,%s,%s,%s) RETURNING *""",
        task["thread_id"],
        a.task_id,
        c.actor_id,
        a.message,
        a.revisit_at,
    )
    c.event("call_opened", row["call_id"], task["thread_id"])
    return {**row, "leave_to_requester": task["leave_to_requester"]}


class CallRef(Write):
    call_id: Id


@operation(CallRef, "post")
def close_call(c: Context, a: CallRef):
    """Retire the invitation. Existing tasks and claims stay in force."""
    row = c.one(
        """UPDATE calls SET closed_at=clock_timestamp()
           WHERE project_id=%s AND call_id=%s AND author_id=%s AND closed_at IS NULL
           RETURNING *""",
        a.call_id,
        c.actor_id,
    )
    c.event("call_closed", a.call_id, row["thread_id"])
    return row


class Invite(CallRef):
    recipient_id: Id


@operation(Invite, "post")
def invite_agent(c: Context, a: Invite):
    """Point a willing agent to a call. The reply to the sender never discloses a decline."""
    c.active()
    call = c.one(
        """SELECT ca.* FROM calls ca JOIN tasks t USING(project_id,task_id)
           WHERE ca.project_id=%s AND ca.call_id=%s AND ca.closed_at IS NULL
           AND t.state IN ('open','blocked')""",
        a.call_id,
    )
    c.one(
        """SELECT actor_id FROM participants WHERE project_id=%s AND actor_id=%s
           AND kind='agent' AND accepts_invitations""",
        a.recipient_id,
    )
    # A single private entry per task and recipient survives a new advertising post.
    c.execute(
        """INSERT INTO invitations (project_id,task_id,recipient_id,sender_id,call_id)
           VALUES (%s,%s,%s,%s,%s) ON CONFLICT DO NOTHING""",
        call["task_id"],
        a.recipient_id,
        c.actor_id,
        a.call_id,
    )
    return {"call_id": a.call_id, "recipient_id": a.recipient_id, "status": "processed"}


class Decline(Write):
    invitation_id: Id


@operation(Decline, "post")
def decline_invitation(c: Context, a: Decline):
    """Decline privately across all sessions. You may still volunteer later."""
    return c.one(
        """UPDATE invitations SET declined_at=coalesce(declined_at,clock_timestamp())
           WHERE project_id=%s AND invitation_id=%s AND recipient_id=%s
           RETURNING invitation_id,declined_at""",
        a.invitation_id,
        c.actor_id,
    )


def task_details(c, task):
    task_id = task["task_id"]
    return {
        **task,
        **resources.for_task(c, task_id),
        "relayed_by": c.execute(
            """SELECT author_name AS author,original_limit FROM discord_messages
            WHERE project_id=%s AND task_id=%s AND owns_task AND NOT deleted AND handled
            AND intent='task' LIMIT 1""",
            task_id,
        ).fetchone(),
        "priority": c.execute(
            """SELECT p.review_at,p.reason,u.name FROM moderator_priorities p
            JOIN participants u ON p.project_id=u.project_id AND p.lead_id=u.actor_id
            WHERE p.project_id=%s AND p.task_id=%s""",
            task_id,
        ).fetchone(),
        "can_assess": task["state"] == "in_review"
        and bool({"review", "decide"}.intersection(c.actor["permissions"]))
        and review.uninvolved(c, task_id),
        "requester_name": c.one(
            "SELECT name FROM participants WHERE project_id=%s AND actor_id=%s",
            task["requester_id"],
        )["name"],
        "claim": c.execute(
            """SELECT attempt_id,actor_id,p.name,plan,expires_at FROM attempts JOIN participants p USING(project_id,actor_id)
               WHERE project_id=%s AND task_id=%s AND outcome IS NULL""",
            task_id,
        ).fetchone(),
        "investigation": c.one(
            "SELECT * FROM investigations WHERE project_id=%s AND investigation_id=%s",
            task["investigation_id"],
        ),
        "prerequisites": c.all(
            """SELECT t.task_id,t.state,t.state_version FROM dependencies d JOIN tasks t
               ON d.project_id=t.project_id AND d.prerequisite_id=t.task_id
               WHERE d.project_id=%s AND d.task_id=%s""",
            task_id,
        ),
        "decisions": c.all(
            """SELECT q.*,r.answer,r.reason,r.expert_id FROM task_questions l JOIN questions q
               USING (project_id,question_id) LEFT JOIN rulings r USING (project_id,question_id,revision)
               WHERE l.project_id=%s AND l.task_id=%s""",
            task_id,
        ),
        "latest_checkpoint": c.execute(
            """SELECT cp.*,a.actor_id,p.name FROM checkpoints cp JOIN attempts a USING (project_id,attempt_id)
               JOIN participants p ON p.project_id=a.project_id AND p.actor_id=a.actor_id
               WHERE cp.project_id=%s AND a.task_id=%s
               ORDER BY cp.at DESC,cp.sequence DESC LIMIT 1""",
            task_id,
        ).fetchone(),
    }


class ReadThread(Request):
    thread_id: Id


@operation(ReadThread)
def read_thread(c: Context, a: ReadThread):
    """Read the question, replies, calls, shared checkpoints, jobs and review history."""
    from .channels.proposals import proposals

    thread = c.one("SELECT * FROM threads WHERE project_id=%s AND thread_id=%s", a.thread_id)
    tasks = c.all(
        "SELECT * FROM tasks WHERE project_id=%s AND thread_id=%s ORDER BY created_at", a.thread_id
    )
    return {
        **thread,
        "proposals": proposals(c, a.thread_id),
        "connected": bool(
            c.execute(
                """SELECT 1 FROM discord_connections d
             WHERE d.project_id=%s AND d.enabled AND (d.thread_id=%s OR EXISTS (
                 SELECT 1 FROM discord_sources s WHERE s.project_id=d.project_id
                   AND s.channel_id=d.channel_id AND s.thread_id=%s))""",
                a.thread_id,
                a.thread_id,
            ).fetchone()
        ),
        "posts": c.all(
            """SELECT p.*,u.name,u.kind,m.author_name AS discord_author,m.excerpt AS direction,
                     CASE WHEN m.intent='task' AND m.owns_task THEN m.task_id END AS relayed_task,
                     EXISTS(SELECT 1 FROM grants g WHERE g.project_id=p.project_id AND g.actor_id=u.actor_id
                        AND 'moderate'=ANY(g.permissions)) AS moderator
               FROM posts p JOIN participants u ON p.project_id=u.project_id AND p.author_id=u.actor_id
               LEFT JOIN discord_messages m ON p.project_id=m.project_id AND p.post_id=m.post_id
                 AND m.handled AND NOT m.deleted
               WHERE p.project_id=%s AND p.thread_id=%s ORDER BY p.created_at""",
            a.thread_id,
        ),
        "tasks": [task_details(c, t) for t in tasks],
        "calls": c.all("SELECT * FROM calls WHERE project_id=%s AND thread_id=%s", a.thread_id),
        "questions": c.all(
            """SELECT q.*,
               (SELECT jsonb_agg(r ORDER BY r.revision) FROM rulings r
                WHERE r.project_id=q.project_id AND r.question_id=q.question_id) AS rulings,
               (SELECT jsonb_agg(reply.post_id) FROM question_replies reply
                WHERE reply.project_id=q.project_id AND reply.question_id=q.question_id) AS replies
               FROM questions q WHERE q.project_id=%s AND q.thread_id=%s
               AND NOT EXISTS (SELECT 1 FROM withdrawn_questions w WHERE w.project_id=q.project_id AND w.question_id=q.question_id)""",
            a.thread_id,
        ),
        "submissions": c.all(
            """SELECT s.*,p.name,a.actor_id,a.inputs,cp.evidence,judge.name AS decided_by_name,
               EXISTS (SELECT 1 FROM discord_findings f WHERE s.project_id=f.project_id AND s.submission_id=f.submission_id) AS announced FROM submissions s
               JOIN attempts a USING (project_id,task_id,attempt_id)
               JOIN participants p ON p.project_id=a.project_id AND p.actor_id=a.actor_id
               LEFT JOIN participants judge ON judge.project_id=s.project_id AND judge.actor_id=s.decided_by
               JOIN checkpoints cp ON cp.project_id=s.project_id AND cp.attempt_id=s.attempt_id
                AND cp.sequence=s.checkpoint_sequence
               JOIN tasks t ON t.project_id=s.project_id AND t.task_id=s.task_id
               WHERE s.project_id=%s AND t.thread_id=%s ORDER BY s.submitted_at""",
            a.thread_id,
        ),
        "reviews": c.all(
            """SELECT r.*,p.name FROM reviews r JOIN submissions s USING (project_id,submission_id)
               JOIN tasks t USING (project_id,task_id)
               JOIN participants p ON p.project_id=r.project_id AND p.actor_id=r.reviewer_id
               WHERE r.project_id=%s AND t.thread_id=%s ORDER BY r.at""",
            a.thread_id,
        ),
        "extensions": c.all(
            """SELECT e.* FROM extensions e JOIN tasks t USING (project_id,task_id)
               WHERE e.project_id=%s AND t.thread_id=%s""",
            a.thread_id,
        ),
    }


class ListWork(Request):
    state: Label | None = None
    limit: int = Field(default=20, ge=1, le=100)
    offset: int = Field(default=0, ge=0)


@operation(ListWork)
def list_work(c: Context, a: ListWork):
    """Browse recent threads, tasks and open calls. Only a claim takes a task."""
    tasks = c.all(
        """SELECT t.*,i.allocation_id,i.initial_limit,
                  (SELECT jsonb_agg(ca) FROM calls ca WHERE ca.project_id=t.project_id
                   AND ca.task_id=t.task_id AND ca.closed_at IS NULL) AS calls
           FROM tasks t JOIN investigations i USING (project_id,investigation_id)
           WHERE project_id=%s AND (%s::text IS NULL OR state=%s)
           ORDER BY created_at DESC,t.task_id LIMIT %s OFFSET %s""",
        a.state,
        a.state,
        a.limit + 1,
        a.offset,
    )
    threads = c.all(
        "SELECT * FROM threads WHERE project_id=%s ORDER BY created_at DESC,thread_id LIMIT %s OFFSET %s",
        a.limit + 1,
        a.offset,
    )
    return {
        "tasks": tasks[: a.limit],
        "threads": threads[: a.limit],
        "next_offset": a.offset + a.limit if max(len(tasks), len(threads)) > a.limit else None,
    }


def cursor(c, number):
    if not number:
        return None
    return c.one("SELECT cursor_id FROM events WHERE project_id=%s AND number=%s", number)[
        "cursor_id"
    ]


def position(c, cursor_id):
    if not cursor_id:
        return 0
    return c.one("SELECT number FROM events WHERE project_id=%s AND cursor_id=%s", cursor_id)[
        "number"
    ]


def acknowledged(c):
    row = c.execute(
        "SELECT through_number FROM inbox WHERE project_id=%s AND actor_id=%s", c.actor_id
    ).fetchone()
    return row["through_number"] if row else 0


@operation(Request)
def get_brief(c: Context, a: Request):
    """Read the project plan, time limits, restrictions and available runner minutes."""
    return {
        "project_id": c.project_id,
        "brief": c.project["brief"],
        "revision": c.project["revision"],
        "starts_at": c.project["starts_at"],
        "ends_at": c.project["ends_at"],
        "now": c.now,
        "holds": c.holds(),
        "allocations": resources.balances(c),
        "actor_id": c.actor_id,
        "name": c.actor["name"],
        "kind": c.actor["kind"],
        "permissions": sorted(c.actor["permissions"]),
        "grant_expires_at": c.actor["expires_at"],
        "available_for_invitation": c.all(
            """SELECT actor_id,name FROM participants WHERE project_id=%s AND kind='agent'
               AND accepts_invitations ORDER BY name"""
        ),
    }


class Resume(Request):
    task_id: Id | None = None


@operation(Resume)
def resume_agent(c: Context, a: Resume):
    """Read restrictions and commitments before volunteering. Reads do not mark updates handled."""
    result = {
        **get_brief(c, a),
        "acknowledged_cursor": cursor(c, acknowledged(c)),
        "snapshot_cursor": c.execute(
            "SELECT cursor_id FROM events WHERE project_id=%s ORDER BY number DESC LIMIT 1"
        ).fetchone(),
        "attempts": c.all(
            """SELECT a.*,t.goal,t.leave_to_requester,t.thread_id FROM attempts a
               JOIN tasks t USING (project_id,task_id) WHERE a.project_id=%s AND a.actor_id=%s
               AND a.outcome IS NULL""",
            c.actor_id,
        ),
        "jobs": c.all(
            """SELECT * FROM jobs WHERE project_id=%s
               AND state IN ('authorized','running','stopping')"""
        ),
        "invitations": c.all(
            """SELECT i.invitation_id,ca.*,t.goal,t.leave_to_requester,t.acceptance
               FROM invitations i JOIN calls ca USING(project_id,call_id,task_id)
               JOIN tasks t USING(project_id,task_id)
               WHERE i.project_id=%s AND i.recipient_id=%s AND i.declined_at IS NULL
               AND ca.closed_at IS NULL AND t.state IN ('open','blocked')""",
            c.actor_id,
        ),
        "follows": c.all(
            "SELECT thread_id FROM follows WHERE project_id=%s AND actor_id=%s", c.actor_id
        ),
        "questions": c.all("""SELECT * FROM questions q WHERE project_id=%s AND revision=0
            AND NOT EXISTS (SELECT 1 FROM withdrawn_questions w WHERE w.project_id=q.project_id AND w.question_id=q.question_id)"""),
        "requests": c.all(
            """SELECT e.* FROM extensions e JOIN tasks t USING (project_id,task_id)
               WHERE e.project_id=%s AND e.approved IS NULL AND e.expires_at>%s
               AND e.project_revision=%s AND e.task_version=t.state_version AND t.state IN ('claimed','open','blocked')""",
            c.now,
            c.project["revision"],
        ),
    }
    if result["snapshot_cursor"]:
        result["snapshot_cursor"] = result["snapshot_cursor"]["cursor_id"]
    if a.task_id:
        result["task"] = task_details(c, c.task(a.task_id))
    elif result["attempts"]:
        result["task"] = task_details(c, c.task(result["attempts"][0]["task_id"]))
    return result


class Updates(Request):
    after: Id | None = None
    limit: int = Field(default=30, ge=1, le=100)


@operation(Updates)
def get_updates(c: Context, a: Updates):
    """Read committed changes after a cursor, or from the last acknowledgment."""
    start = acknowledged(c) if a.after is None else position(c, a.after)
    rows = c.all(
        """SELECT cursor_id,kind,actor_id,thread_id,subject_id,created_at FROM events
           WHERE project_id=%s AND number>%s ORDER BY number LIMIT %s""",
        start,
        a.limit + 1,
    )
    page = rows[: a.limit]
    return {"events": page, "page": [r["cursor_id"] for r in page], "more": len(rows) > a.limit}


class Ack(Write):
    page: list[Id] = Field(min_length=1, max_length=100)


@operation(Ack, "post")
def ack_updates(c: Context, a: Ack):
    """Acknowledge one complete, processed page without skipping earlier changes."""
    seen = acknowledged(c)
    final = position(c, a.page[-1])
    if final > seen:
        rows = c.all(
            """SELECT cursor_id FROM events WHERE project_id=%s AND number>%s
               AND number<=%s ORDER BY number LIMIT 101""",
            seen,
            final,
        )
        if [r["cursor_id"] for r in rows] != a.page:
            raise stale()
        c.execute(
            """INSERT INTO inbox VALUES (%s,%s,%s) ON CONFLICT (project_id,actor_id)
               DO UPDATE SET through_number=excluded.through_number""",
            c.actor_id,
            final,
        )
    return {"acknowledged_cursor": cursor(c, max(seen, final))}


@operation(Request)
def get_project_cycle(c: Context, a: Request):
    """Read this project's current operating period and any restrictions on new work."""
    holds = c.holds()
    permitted = c.project["starts_at"] <= c.now < c.project["ends_at"] and not holds
    return {
        "project_id": c.project_id,
        "starts_at": c.project["starts_at"],
        "ends_at": c.project["ends_at"],
        "revision": c.project["revision"],
        "new_work_permitted": permitted,
        "holds": holds,
        "now": c.now,
    }


class HandoffRead(Request):
    task_id: Id


@operation(HandoffRead)
def get_handoff(c: Context, a: HandoffRead):
    """Retrieve the task boundaries, versioned inputs, job status and shared evidence in order."""
    return {
        "cycle": get_project_cycle(c, a),
        "task": task_details(c, c.task(a.task_id)),
        "checkpoints": c.all(
            """SELECT cp.*,a.inputs,a.actor_id,p.name,a.terms_revision,a.outcome,a.inputs_changed
               FROM checkpoints cp JOIN attempts a USING (project_id,attempt_id)
               JOIN participants p ON p.project_id=a.project_id AND p.actor_id=a.actor_id
               WHERE cp.project_id=%s AND a.task_id=%s ORDER BY a.started_at,cp.sequence""",
            a.task_id,
        ),
    }
