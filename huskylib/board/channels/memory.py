"""Rebuild the authorized view from its sources, including after a restart."""

from ..core import Context, Id, operation
from .common import Destination, connection, sources, visible


def facts(c, d, task_id):
    task = visible(c, d, task_id)
    claim = c.execute(
        """SELECT p.name,a.expires_at,a.inputs_changed FROM attempts a
        JOIN participants p USING(project_id,actor_id)
        WHERE project_id=%s AND task_id=%s AND outcome IS NULL""",
        task_id,
    ).fetchone()
    notes = c.all(
        """SELECT p.name,cp.at,cp.sequence,cp.evidence,a.inputs_changed,a.attempt_id
        FROM checkpoints cp JOIN attempts a USING(project_id,attempt_id)
        JOIN participants p ON p.project_id=a.project_id AND p.actor_id=a.actor_id
        WHERE cp.project_id=%s AND a.task_id=%s AND a.terms_revision=%s
        ORDER BY cp.at DESC,cp.sequence DESC LIMIT 3""",
        task_id,
        task["terms_revision"],
    )
    for note in notes:
        evidence = note.pop("evidence")
        for field in ("observation", "limitations", "location", "next_step", "next_update_at"):
            note[field] = (evidence.get(field) or "")[:400]
    submission = c.execute(
        """SELECT s.submission_id,p.name,s.answer,s.disposition,s.reason,
        s.submitted_at,judge.name AS judge,cp.evidence->>'location' AS location,
        cp.evidence->>'limitations' AS limitations
        FROM submissions s JOIN attempts a USING(project_id,attempt_id,task_id)
        JOIN participants p ON p.project_id=a.project_id AND p.actor_id=a.actor_id
        LEFT JOIN participants judge ON judge.project_id=s.project_id AND judge.actor_id=s.decided_by
        JOIN checkpoints cp ON cp.project_id=s.project_id AND cp.attempt_id=s.attempt_id
          AND cp.sequence=s.checkpoint_sequence
        WHERE s.project_id=%s AND s.task_id=%s ORDER BY s.submitted_at DESC LIMIT 1""",
        task_id,
    ).fetchone()
    # A past acceptance may belong to an earlier ruling. The task state is authoritative.
    if submission and (
        task["state"] not in ("accepted", "in_review") and submission["disposition"] != "returned"
    ):
        submission = None
    if submission:
        for key in ("answer", "reason", "location", "limitations"):
            submission[key] = (submission[key] or "")[:600]
        submission["reviews"] = c.all(
            """SELECT p.name,r.verdict,left(r.findings,240) AS findings
           FROM reviews r JOIN participants p ON p.project_id=r.project_id AND p.actor_id=r.reviewer_id
           WHERE r.project_id=%s AND r.submission_id=%s ORDER BY r.at DESC LIMIT 3""",
            submission["submission_id"],
        )
    decisions = c.all(
        """SELECT q.question,q.revision,r.answer,r.reason,q.question_id
        FROM task_questions t JOIN questions q USING(project_id,question_id)
        LEFT JOIN rulings r USING(project_id,question_id,revision)
        WHERE t.project_id=%s AND t.task_id=%s AND q.thread_id=ANY(%s)
        ORDER BY q.question_id LIMIT 8""",
        task_id,
        sources(c, d),
    )
    jobs = c.all(
        """SELECT state,deadline FROM jobs WHERE project_id=%s AND task_id=%s
        AND state IN ('authorized','running','stopping')""",
        task_id,
    )
    return {
        **{
            k: task[k]
            for k in (
                "task_id",
                "thread_id",
                "goal",
                "leave_to_requester",
                "acceptance",
                "state",
                "terms_revision",
                "state_version",
            )
        },
        "claim": claim,
        "checkpoints": notes,
        "submission": submission,
        "decisions": decisions,
        "jobs": jobs,
    }


def posts(c, d, limit=12):
    # No raw grants, private inbox entries, receipts, costs or sponsorship in model input.
    return c.all(
        """SELECT m.thread_id,m.post_id,left(m.body,500) AS body,m.corrects,p.name,m.created_at
        FROM posts m JOIN participants p ON p.project_id=m.project_id AND p.actor_id=m.author_id
        WHERE m.project_id=%s AND m.thread_id=ANY(%s) AND m.author_id<>%s
        AND NOT EXISTS (SELECT 1 FROM posts fix WHERE fix.project_id=m.project_id AND fix.thread_id=m.thread_id AND fix.corrects=m.post_id)
        ORDER BY m.created_at DESC LIMIT %s""",
        sources(c, d),
        d["moderator_id"],
        limit,
    )


def changes(c, d, after, limit=100):
    return c.all(
        """SELECT e.number,e.kind,e.subject_id,e.thread_id,e.created_at FROM events e
                    WHERE e.project_id=%s AND e.number>%s AND e.thread_id=ANY(%s)
                    AND e.actor_id IS DISTINCT FROM %s ORDER BY e.number LIMIT %s""",
        after,
        sources(c, d),
        d["moderator_id"],
        limit,
    )


class Resume(Destination):
    task_id: Id | None = None


@operation(Resume, "moderate")
def resume_channel(c: Context, a: Resume):
    """Read the channel's requests, promises and the live work the channel may see."""
    d = connection(c, a)
    allowed = sources(c, d)
    fields = """m.message_id,m.author_name,m.revision,m.changed_at,m.reply_to,m.excerpt,
        m.shortened,m.intent,m.task_id,m.owns_task,m.urgent"""
    recent = c.all(
        f"""SELECT {fields} FROM discord_messages m
        WHERE m.project_id=%s AND m.channel_id=%s AND NOT deleted AND handled AND excerpt IS NOT NULL
        ORDER BY revision DESC LIMIT 30""",
        a.channel_id,
    )
    pending = c.all(
        f"""SELECT {fields} FROM discord_messages m
        WHERE m.project_id=%s AND m.channel_id=%s AND NOT deleted AND NOT handled
        ORDER BY urgent DESC,revision LIMIT 12""",
        a.channel_id,
    )
    for row in pending:
        if row["reply_to"]:
            row["parent"] = (
                c.execute(
                    """SELECT task_id,excerpt FROM discord_messages
                WHERE project_id=%s AND channel_id=%s AND message_id=%s AND NOT deleted""",
                    a.channel_id,
                    row["reply_to"],
                ).fetchone()
                or c.execute(
                    """SELECT task_id,sent_summary AS excerpt FROM discord_deliveries
                   WHERE project_id=%s AND channel_id=%s AND discord_id=%s
                   AND state='confirmed' AND sent_summary IS NOT NULL""",
                    a.channel_id,
                    row["reply_to"],
                ).fetchone()
            )
    promises = c.all(
        """SELECT message_id,task_id,watch,due_at FROM discord_promises
        WHERE project_id=%s AND channel_id=%s AND delivered_at IS NULL AND withdrawn_at IS NULL
        ORDER BY due_at""",
        a.channel_id,
    )
    # Keep summary entries linked to their current sources. An edit or deletion
    # cannot leave a stale paraphrase for the next session.
    summary = c.all(
        """SELECT m.message_id,m.revision,m.excerpt,m.intent,t.task_id,t.state
        FROM discord_messages m LEFT JOIN tasks t USING(project_id,task_id)
        WHERE m.project_id=%s AND m.channel_id=%s AND NOT deleted AND handled
          AND m.intent IN ('task','follow','governance','invite','ruling','extension','narrow')
        ORDER BY m.revision DESC LIMIT 30""",
        a.channel_id,
    )
    task_ids = [a.task_id] if a.task_id else []
    task_ids.extend(
        row["parent"]["task_id"]
        for row in pending
        if row.get("parent") and row["parent"]["task_id"]
    )
    task_ids.extend(x["task_id"] for x in promises[:10] if x["task_id"])
    task_ids.extend(
        x["task_id"]
        for x in c.all(
            """SELECT t.task_id FROM tasks t
        LEFT JOIN moderator_priorities p USING(project_id,task_id)
        WHERE project_id=%s AND thread_id=ANY(%s) ORDER BY p.review_at NULLS LAST,t.created_at DESC
        LIMIT 15""",
            allowed,
        )
    )
    tasks = [facts(c, d, key) for key in dict.fromkeys(task_ids)]
    replies = c.all(
        """SELECT discord_id,message_id,sent_summary,task_id,confirmed_at
        FROM discord_deliveries WHERE project_id=%s AND channel_id=%s
        AND state='confirmed' AND sent_summary IS NOT NULL ORDER BY confirmed_at DESC LIMIT 15""",
        a.channel_id,
    )
    deliveries = c.all(
        """SELECT delivery_id,state,message_id,task_id,kind FROM discord_deliveries
        WHERE project_id=%s AND channel_id=%s AND state NOT IN ('confirmed','superseded')
        ORDER BY created_at LIMIT 30""",
        a.channel_id,
    )
    return {
        "now": c.now,
        "zone": d["zone"],
        "history_gap": d["history_gap"],
        "messages": recent,
        "summary": summary,
        "pending": pending,
        "replies": replies,
        "promises": promises,
        "deliveries": deliveries,
        "channel_revision": d["revision"],
        "processed_revision": d["processed_revision"],
        "board_cursor": d["board_cursor"],
        "board_changes": changes(c, d, d["board_cursor"]),
        "thread_id": d["thread_id"],
        "topics": c.all(
            "SELECT thread_id,title FROM threads WHERE project_id=%s AND thread_id=ANY(%s)", allowed
        ),
        "posts": posts(c, d),
        "tasks": tasks,
        "questions": c.all(
            """SELECT q.thread_id,q.question_id,left(q.question,400) AS question,
                        q.revision,left(r.answer,400) AS answer FROM questions q
                        LEFT JOIN rulings r USING(project_id,question_id,revision)
                        WHERE project_id=%s AND thread_id=ANY(%s) AND NOT EXISTS (SELECT 1 FROM withdrawn_questions w WHERE w.project_id=q.project_id AND w.question_id=q.question_id) ORDER BY q.revision,q.question_id LIMIT 12""",
            allowed,
        ),
        "invitees": c.all("""SELECT name FROM participants WHERE project_id=%s AND kind='agent'
                         AND accepts_invitations ORDER BY name LIMIT 50"""),
        "allow_model": d["model_calls_limit"] > 0,
        "paused": bool(c.holds()) or c.project["ends_at"] <= c.now,
    }
