"""Preserve a human ruling and trace the work that relied on each version."""

from pydantic import Field

from . import work
from .core import Context, Error, Id, Text, Write, operation, stale
from .discussion import Post, post
from .review import independent


class Question(Write):
    thread_id: Id
    question: Text
    alternatives: Text
    evidence: Text


@operation(Question, "post")
def request_decision(c: Context, a: Question):
    """Ask a subject expert for a ruling. Link only tasks that actually depend on it."""
    row = c.one(
        """INSERT INTO questions(project_id,thread_id,requester_id,question,alternatives,evidence)
           VALUES (%s,%s,%s,%s,%s,%s) RETURNING *""",
        a.thread_id,
        c.actor_id,
        a.question,
        a.alternatives,
        a.evidence,
    )
    c.event("decision_requested", row["question_id"], a.thread_id)
    return row


class Reply(Write):
    question_id: Id
    body: Text


@operation(Reply, "post")
def respond_to_request(c: Context, a: Reply):
    """Discuss a decision request without making a ruling."""
    question = c.one(
        "SELECT * FROM questions WHERE project_id=%s AND question_id=%s", a.question_id
    )
    reply = post(
        c,
        Post(
            project_id=c.project_id,
            operation_id=a.operation_id,
            thread_id=question["thread_id"],
            body=a.body,
        ),
    )
    c.execute(
        "INSERT INTO question_replies VALUES (%s,%s,%s,%s)",
        a.question_id,
        question["thread_id"],
        reply["post_id"],
    )
    return reply


class Ruling(Write):
    question_id: Id
    expected_revision: int = Field(ge=0)
    answer: Text
    reason: Text


def recheck_dependents(c, question_id):
    affected = c.all(
        """WITH RECURSIVE affected(project_id,task_id) AS (
               SELECT project_id,task_id FROM task_questions
               WHERE project_id=%s AND question_id=%s
               UNION
               SELECT d.project_id,d.task_id FROM dependencies d JOIN affected a
               ON a.project_id=d.project_id AND a.task_id=d.prerequisite_id
           ) SELECT t.* FROM affected JOIN tasks t USING (project_id,task_id)
             WHERE t.state <> 'canceled'""",
        question_id,
    )
    # Retain earlier approvals on their submissions. Remove every affected
    # acceptance from the current plan before reevaluating any prerequisite.
    for t in affected:
        task_id = t["task_id"]
        if t["state"] == "claimed":
            c.set_state(task_id, "claimed")
            c.execute(
                """UPDATE attempts SET inputs_changed=true WHERE project_id=%s AND task_id=%s
                   AND outcome IS NULL""",
                task_id,
            )
            c.execute(
                """UPDATE jobs SET state='stopping' WHERE project_id=%s AND task_id=%s
                   AND state IN ('authorized','running')""",
                task_id,
            )
        else:
            c.execute(
                """UPDATE submissions SET disposition='superseded',reason='An input changed.'
                   WHERE project_id=%s AND task_id=%s AND disposition IS NULL""",
                task_id,
            )
            c.execute(
                "UPDATE tasks SET state='blocked' WHERE project_id=%s AND task_id=%s", task_id
            )
    for t in affected:
        task_id = t["task_id"]
        if t["state"] != "claimed":
            c.set_state(task_id, work.ready_state(c, task_id))
        c.event("recheck_inputs", task_id, t["thread_id"])
    return len(affected)


@operation(Ruling, "expert")
def decide_question(c: Context, a: Ruling):
    """Resolve or supersede a research question as the appointed human expert."""
    q = c.one("SELECT * FROM questions WHERE project_id=%s AND question_id=%s", a.question_id)
    if (
        q["revision"] != a.expected_revision
        or c.execute(
            "SELECT 1 FROM withdrawn_questions WHERE project_id=%s AND question_id=%s",
            a.question_id,
        ).fetchone()
    ):
        raise stale()
    if c.execute(
        "SELECT 1 FROM participants WHERE project_id=%s AND actor_id=%s AND operator_id=%s",
        q["requester_id"],
        c.actor["operator_id"],
    ).fetchone():
        raise Error("conflict_of_interest", "An uninvolved expert must make this ruling.")
    for row in c.all(
        "SELECT task_id FROM task_questions WHERE project_id=%s AND question_id=%s",
        a.question_id,
    ):
        independent(c, row["task_id"])
    revision = c.one(
        """UPDATE questions SET revision=revision+1
           WHERE project_id=%s AND question_id=%s RETURNING revision""",
        a.question_id,
    )["revision"]
    row = c.one(
        """INSERT INTO rulings(project_id,question_id,revision,expert_id,answer,reason)
           VALUES (%s,%s,%s,%s,%s,%s) RETURNING *""",
        a.question_id,
        revision,
        c.actor_id,
        a.answer,
        a.reason,
    )
    c.event("ruling", a.question_id, q["thread_id"])
    return {**row, "tasks_to_recheck": recheck_dependents(c, a.question_id)}
