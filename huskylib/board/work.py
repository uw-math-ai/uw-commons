"""Tasks, claims, and the evidence that survives a change of worker."""

from datetime import timedelta
from typing import Literal

from psycopg.types.json import Jsonb
from pydantic import BaseModel, ConfigDict, Field, PositiveInt

from . import resources
from .core import (
    Context,
    Error,
    Id,
    Label,
    Request,
    Text,
    UtcTime,
    Write,
    invalid,
    operation,
    stale,
    unavailable,
)

LEASE = timedelta(minutes=15)


class NewSession(Write):
    label: Label
    capabilities: list[Label] = Field(default_factory=list, max_length=30)


@operation(NewSession, "work")
def open_session(c: Context, a: NewSession):
    """Register a new execution session. This does not take control of earlier work."""
    return c.one(
        """INSERT INTO sessions (project_id,actor_id,grant_id,label,capabilities)
           VALUES (%s,%s,%s,%s,%s) RETURNING session_id,actor_id,label,capabilities""",
        c.actor_id,
        c.actor["grant_id"],
        a.label,
        a.capabilities,
    )


class Proposal(Write):
    thread_id: Id
    goal: Text
    leave_to_requester: Text
    acceptance: Text
    stop_when: Text
    investigation_id: Id | None = None
    planned_minutes: int = Field(default=0, ge=0, le=1000000)


def propose(c, a, *, exploration=False):
    c.one("SELECT thread_id FROM threads WHERE project_id=%s AND thread_id=%s", a.thread_id)
    investigation = resources.investigation(c, a, exploration=exploration)
    task = c.one(
        """INSERT INTO tasks
           (project_id,thread_id,investigation_id,requester_id,goal,leave_to_requester,acceptance)
           VALUES (%s,%s,%s,%s,%s,%s,%s) RETURNING *""",
        a.thread_id,
        investigation["investigation_id"],
        c.actor_id,
        a.goal,
        a.leave_to_requester,
        a.acceptance,
    )
    c.event("task_proposed", task["task_id"], a.thread_id)
    return task


@operation(Proposal, "post")
def propose_task(c: Context, a: Proposal):
    """Ask for an outcome. Preserve what the requester wants to do personally."""
    return propose(c, a)


def prerequisites(c, task_id):
    rows = c.all(
        """SELECT t.task_id,t.state,t.state_version FROM dependencies d JOIN tasks t
           ON t.project_id=d.project_id AND t.task_id=d.prerequisite_id
           WHERE d.project_id=%s AND d.task_id=%s ORDER BY t.task_id""",
        task_id,
    )
    questions = c.all(
        """SELECT q.question_id, q.revision FROM task_questions l JOIN questions q
           USING (project_id,question_id) WHERE l.project_id=%s AND l.task_id=%s""",
        task_id,
    )
    inputs = {str(r["task_id"]): r["state_version"] for r in rows}
    inputs.update(
        {f"decision:{q['question_id']}": q["revision"] for q in questions if q["revision"]}
    )
    ready = all(r["state"] == "accepted" for r in rows) and all(q["revision"] for q in questions)
    # A worker handing off after a Discord edit cannot reopen the old terms.
    withdrawn = c.execute(
        """SELECT 1 FROM discord_messages WHERE project_id=%s AND task_id=%s AND owns_task
           AND (deleted OR NOT handled OR intent IS DISTINCT FROM 'task')""",
        task_id,
    ).fetchone()
    return inputs, ready and not withdrawn


def ready_state(c, task_id):
    return "open" if prerequisites(c, task_id)[1] else "blocked"


def add_edge(c, task_id, prerequisite):
    c.task(prerequisite)
    cycle = c.execute(
        """WITH RECURSIVE upstream(project_id,task_id) AS (
             SELECT %s::text AS project_id, %s::uuid AS task_id
             UNION
             SELECT d.project_id,d.prerequisite_id FROM dependencies d JOIN upstream u
               ON d.project_id=u.project_id AND d.task_id=u.task_id
           ) SELECT 1 FROM upstream WHERE task_id=%s""",
        prerequisite,
        task_id,
    ).fetchone()
    if cycle:
        raise invalid("This dependency would make the tasks wait for each other.")
    c.execute(
        "INSERT INTO dependencies VALUES (%s,%s,%s) ON CONFLICT DO NOTHING",
        task_id,
        prerequisite,
    )


def link_question(c, task_id, question_id):
    c.execute(
        "INSERT INTO task_questions VALUES (%s,%s,%s) ON CONFLICT DO NOTHING",
        task_id,
        question_id,
    )


class Dependency(Write):
    task_id: Id
    state_version: PositiveInt
    prerequisite_id: Id | None = None
    question_id: Id | None = None


@operation(Dependency, "post")
def add_dependency(c: Context, a: Dependency):
    """Add a prerequisite to an unclaimed task. The board checks for cycles."""
    task = c.task(a.task_id)
    if task["requester_id"] != c.actor_id:
        c.require("lead")
    if task["state"] not in ("open", "blocked") or task["state_version"] != a.state_version:
        raise stale()
    if (a.prerequisite_id is None) == (a.question_id is None):
        raise invalid("Choose one prerequisite task or question.")
    if a.prerequisite_id:
        add_edge(c, a.task_id, a.prerequisite_id)
    else:
        link_question(c, a.task_id, a.question_id)
    c.event("dependency_added", a.task_id, task["thread_id"])
    return c.set_state(a.task_id, ready_state(c, a.task_id))


def expire_claims(c):
    ended = c.execute(
        """UPDATE attempts SET outcome='expired'
           WHERE project_id=%s AND outcome IS NULL AND expires_at<=%s
           RETURNING attempt_id,task_id""",
        c.now,
    ).fetchall()
    for row in ended:
        task = c.set_state(row["task_id"], ready_state(c, row["task_id"]))
        c.event("lease_expired", row["attempt_id"], task["thread_id"], system=True)


def session(c, session_id, *, destination=False):
    row = c.one(
        """SELECT s.actor_id,s.grant_id,g.expires_at,g.permissions FROM sessions s JOIN grants g
           USING (project_id,actor_id,grant_id)
           WHERE s.project_id=%s AND s.session_id=%s AND s.actor_id=%s
             AND 'work'=ANY(g.permissions) AND g.revoked_at IS NULL AND g.expires_at>%s""",
        session_id,
        c.actor_id,
        c.now,
    )
    if not destination and row["grant_id"] != c.actor["grant_id"]:
        raise unavailable()
    return row


class Take(Write):
    session_id: Id
    plan: Text
    funding: resources.Funding


class Claim(Take):
    task_id: Id
    terms_revision: PositiveInt
    state_version: PositiveInt


class Experiment(Take, Proposal):
    pass


def claim(c, a, task):
    c.require("work")
    c.active()
    session(c, a.session_id)
    if task["state"] == "claimed":
        raise Error("already_claimed", "Another worker holds the task. Read the thread to help.")
    task_id = task["task_id"]
    inputs, ready = prerequisites(c, task_id)
    if not ready or task["state"] != "open":
        raise stale()
    if c.execute(
        "SELECT 1 FROM attempts WHERE project_id=%s AND actor_id=%s AND outcome IS NULL",
        c.actor_id,
    ).fetchone():
        raise Error("capacity_full", "Finish or hand off the current task before taking another.")
    resources.reserve(c, task, a.funding)
    attempt = c.one(
        """INSERT INTO attempts
           (project_id,task_id,actor_id,session_id,plan,project_funded,terms_revision,inputs,expires_at)
           VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s) RETURNING *""",
        task_id,
        c.actor_id,
        a.session_id,
        a.plan,
        a.funding.source == "project",
        task["terms_revision"],
        Jsonb(inputs),
        min(c.now + LEASE, c.project["ends_at"], c.actor["expires_at"]),
    )
    current = c.set_state(task_id, "claimed")
    c.event("claimed", attempt["attempt_id"], task["thread_id"])
    return {
        **attempt_info(c, attempt),
        "state": current["state"],
        "state_version": current["state_version"],
        "leave_to_requester": current["leave_to_requester"],
    }


@operation(Claim, "work")
def claim_task(c: Context, a: Claim):
    """Take one open task for 15 minutes or until the grant or project ends."""
    task = c.task(a.task_id)
    if (a.terms_revision, a.state_version) != (task["terms_revision"], task["state_version"]):
        if task["state"] == "claimed":
            raise Error("already_claimed", "Another worker holds this task.")
        raise stale()
    return claim(c, a, task)


@operation(Experiment, "explore")
def start_experiment(c: Context, a: Experiment):
    """Propose and claim a bounded experiment together. State when to stop."""
    c.require("post")
    task = propose(c, a, exploration=True)
    return claim(c, a, task)


class AttemptRead(Request):
    attempt_id: Id


def attempt_info(c, attempt):
    latest = c.execute(
        """SELECT * FROM checkpoints WHERE project_id=%s AND attempt_id=%s
           ORDER BY sequence DESC LIMIT 1""",
        attempt["attempt_id"],
    ).fetchone()
    actions = []
    funds = resources.for_task(c, attempt["task_id"])
    if (
        not attempt["outcome"]
        and attempt["actor_id"] == c.actor_id
        and "work" in c.actor["permissions"]
        and c.execute(
            """SELECT 1 FROM sessions WHERE project_id=%s AND session_id=%s
                      AND grant_id=%s""",
            attempt["session_id"],
            c.actor["grant_id"],
        ).fetchone()
    ):
        actions = ["checkpoint", "checkpoint_and_release"]
        if not funds["jobs"]:
            actions.append("release_claim")
        if (
            not attempt["inputs_changed"]
            and c.project["starts_at"] <= c.now < c.project["ends_at"]
            and not any(h["action"] == "stop" for h in c.holds())
        ):
            actions += ["renew_claim", "transfer_attempt"]
            if latest and not funds["jobs"]:
                actions.append("submit_result")
    return {
        **attempt,
        "checkpoint": latest,
        "checkpoint_sequence": latest["sequence"] if latest else 0,
        "actions": actions,
        **funds,
    }


@operation(AttemptRead)
def get_attempt(c: Context, a: AttemptRead):
    """Read the current controller, expiry, latest checkpoint, outstanding jobs and funds."""
    return attempt_info(
        c, c.one("SELECT * FROM attempts WHERE project_id=%s AND attempt_id=%s", a.attempt_id)
    )


class Control(Write):
    session_id: Id
    attempt_id: Id
    control_revision: PositiveInt


def controlled(c, a):
    attempt = c.one(
        "SELECT * FROM attempts WHERE project_id=%s AND attempt_id=%s AND actor_id=%s",
        a.attempt_id,
        c.actor_id,
    )
    if attempt["outcome"]:
        raise Error("lease_expired", "That attempt has ended. Check for a successor.")
    if (attempt["session_id"], attempt["control_revision"]) != (a.session_id, a.control_revision):
        raise Error("stale_control", "Another session now controls this attempt.")
    session(c, a.session_id)
    return attempt


class Renew(Control):
    activity: Literal["working", "supervising_job", "handoff"]
    next_check_at: UtcTime


@operation(Renew, "work")
def renew_claim(c: Context, a: Renew):
    """Renew a supervised attempt without changing the plan or budget."""
    attempt = controlled(c, a)
    c.active(renewal=True)
    if attempt["inputs_changed"]:
        raise stale()
    expiry = min(c.now + LEASE, c.project["ends_at"], c.actor["expires_at"])
    if not c.now < a.next_check_at <= expiry:
        raise invalid("Choose the next check within the new lease.")
    if a.activity == "supervising_job" and not resources.for_task(c, attempt["task_id"])["jobs"]:
        raise invalid("There is no outstanding job for this task.")
    c.conn.execute(
        "UPDATE attempts SET expires_at=%s WHERE project_id=%s AND attempt_id=%s",
        (expiry, c.project_id, a.attempt_id),
    )
    return {"attempt_id": a.attempt_id, "expires_at": expiry}


class Transfer(Control):
    target_session_id: Id


@operation(Transfer, "work")
def transfer_attempt(c: Context, a: Transfer):
    """Hand control to a session of this agent without restarting any job."""
    current = controlled(c, a)
    c.active(renewal=True)
    if current["inputs_changed"]:
        raise stale()
    target = session(c, a.target_session_id, destination=True)
    if current["project_funded"] and "spend" not in target["permissions"]:
        raise unavailable()
    if a.session_id == a.target_session_id:
        raise invalid("Choose a different session of this agent.")
    attempt = c.conn.execute(
        """UPDATE attempts SET session_id=%s,control_revision=control_revision+1,
           expires_at=least(expires_at,%s) WHERE project_id=%s AND attempt_id=%s RETURNING *""",
        (a.target_session_id, target["expires_at"], c.project_id, a.attempt_id),
    ).fetchone()
    c.event("control_transferred", a.attempt_id, c.task(attempt["task_id"])["thread_id"])
    return attempt_info(c, attempt)


class Evidence(BaseModel):
    model_config = ConfigDict(extra="forbid")
    inputs: list[Label] = Field(min_length=1, max_length=24)
    location: Text
    steps: Text
    observation: Text
    limitations: Text
    next_step: Text
    next_update_at: UtcTime | None = None


class Checkpoint(Control):
    previous_sequence: int = Field(ge=0)
    evidence: Evidence


def save(c, a, attempt):
    current = c.one(
        """SELECT coalesce(max(sequence),0) AS n FROM checkpoints
           WHERE project_id=%s AND attempt_id=%s""",
        a.attempt_id,
    )["n"]
    if current != a.previous_sequence:
        raise stale()
    row = c.one(
        """INSERT INTO checkpoints (project_id,attempt_id,sequence,session_id,evidence)
           VALUES (%s,%s,%s,%s,%s) RETURNING *""",
        a.attempt_id,
        current + 1,
        a.session_id,
        Jsonb(a.evidence.model_dump(mode="json", exclude_none=True)),
    )
    c.event("checkpoint", a.attempt_id, c.task(attempt["task_id"])["thread_id"])
    return row


@operation(Checkpoint, "work")
def checkpoint(c: Context, a: Checkpoint):
    """Append evidence and a next step to the live attempt."""
    return save(c, a, controlled(c, a))


def end(c, attempt, outcome):
    c.conn.execute(
        "UPDATE attempts SET outcome=%s WHERE project_id=%s AND attempt_id=%s",
        (outcome, c.project_id, attempt["attempt_id"]),
    )
    state = "in_review" if outcome == "submitted" else ready_state(c, attempt["task_id"])
    task = c.set_state(attempt["task_id"], state)
    c.event(outcome, attempt["attempt_id"], task["thread_id"])
    return task


class Handoff(Checkpoint):
    prerequisite_id: Id | None = None
    question_id: Id | None = None


@operation(Handoff, "work")
def checkpoint_and_release(c: Context, a: Handoff):
    """Save a handoff, link any prerequisite and make the task available when ready."""
    attempt = controlled(c, a)
    saved = save(c, a, attempt)
    if a.prerequisite_id:
        add_edge(c, attempt["task_id"], a.prerequisite_id)
    if a.question_id:
        link_question(c, attempt["task_id"], a.question_id)
    return {"checkpoint": saved, "task": end(c, attempt, "released")}


class Release(Control):
    checkpoint_sequence: int = Field(ge=0)


@operation(Release, "work")
def release_claim(c: Context, a: Release):
    """Release when nothing changed since the cited checkpoint, or no work began."""
    attempt = controlled(c, a)
    info = attempt_info(c, attempt)
    if info["checkpoint_sequence"] != a.checkpoint_sequence:
        raise stale()
    if info["jobs"]:
        raise invalid("Save a checkpoint describing the running job before leaving.")
    return end(c, attempt, "released")


class Cancellation(Write):
    task_id: Id
    state_version: PositiveInt
    reason: Text


@operation(Cancellation, "lead")
def cancel_task(c: Context, a: Cancellation):
    """End unfinished work. Keep evidence and reservations for jobs awaiting a host report."""
    task = c.task(a.task_id)
    if task["state_version"] != a.state_version or task["state"] in ("canceled", "accepted"):
        raise stale()
    c.execute(
        """UPDATE attempts SET outcome='canceled' WHERE project_id=%s AND task_id=%s
           AND outcome IS NULL""",
        a.task_id,
    )
    c.execute(
        """UPDATE jobs SET state='stopping' WHERE project_id=%s AND task_id=%s
           AND state IN ('authorized','running')""",
        a.task_id,
    )
    c.execute(
        """UPDATE calls SET closed_at=clock_timestamp()
           WHERE project_id=%s AND task_id=%s AND closed_at IS NULL""",
        a.task_id,
    )
    c.conn.execute(
        """UPDATE submissions SET disposition='superseded',decided_by=%s,reason=%s
           WHERE project_id=%s AND task_id=%s AND disposition IS NULL""",
        (c.actor_id, a.reason, c.project_id, a.task_id),
    )
    current = c.conn.execute(
        """UPDATE tasks SET state='canceled',state_version=state_version+1,
           canceled_by=%s,cancellation_reason=%s WHERE project_id=%s AND task_id=%s RETURNING *""",
        (c.actor_id, a.reason, c.project_id, a.task_id),
    ).fetchone()
    resources.settle_unused(c, a.task_id)
    c.event("task_canceled", a.task_id, task["thread_id"])
    return {**current, **resources.for_task(c, a.task_id)}
