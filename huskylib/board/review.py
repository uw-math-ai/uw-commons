"""Freeze a submission, check its evidence, then let an independent person decide."""

from typing import Literal

from pydantic import PositiveInt

from . import resources, work
from .core import (
    Context,
    Error,
    Id,
    Label,
    Request,
    Text,
    Write,
    invalid,
    operation,
    stale,
    unavailable,
)


def credit(c, task_id, role, evidence):
    return c.one(
        """INSERT INTO contributions (project_id,task_id,actor_id,role,evidence)
           VALUES (%s,%s,%s,%s,%s) RETURNING *""",
        task_id,
        c.actor_id,
        role,
        evidence,
    )


class Submit(work.Control):
    terms_revision: PositiveInt
    checkpoint_sequence: PositiveInt
    inputs: dict[str, PositiveInt]
    answer: Text


def check_inputs(c, attempt):
    task = c.task(attempt["task_id"])
    inputs, ready = work.prerequisites(c, task["task_id"])
    if (
        attempt["inputs_changed"]
        or not ready
        or task["terms_revision"] != attempt["terms_revision"]
        or inputs != attempt["inputs"]
    ):
        raise stale()
    return task


@operation(Submit, "work")
def submit_result(c: Context, a: Submit):
    """Submit the last checkpoint for independent review. The claim ends on submission."""
    attempt = work.controlled(c, a)
    c.active(renewal=True)
    task = check_inputs(c, attempt)
    if a.terms_revision != task["terms_revision"] or a.inputs != attempt["inputs"]:
        raise stale()
    info = work.attempt_info(c, attempt)
    if a.checkpoint_sequence != info["checkpoint_sequence"]:
        raise stale()
    if info["jobs"]:
        raise Error("job_unconfirmed", "Reconcile the outstanding job before submitting.")
    row = c.one(
        """INSERT INTO submissions (project_id,task_id,attempt_id,checkpoint_sequence,answer)
           VALUES (%s,%s,%s,%s,%s) RETURNING *""",
        task["task_id"],
        a.attempt_id,
        a.checkpoint_sequence,
        a.answer,
    )
    resources.settle_unused(c, task["task_id"])
    current = work.end(c, attempt, "submitted")
    credit(c, task["task_id"], "submission", a.answer)
    return {**row, "state": current["state"], "state_version": current["state_version"]}


class Assessment(Write):
    submission_id: Id
    state_version: PositiveInt


def uninvolved(c, task_id):
    # Check the operator of every contributor, including other agents under their control.
    return (
        c.execute(
            """SELECT 1 FROM participants p WHERE p.project_id=%s AND p.operator_id=%s AND
           (p.actor_id IN (SELECT requester_id FROM tasks WHERE project_id=p.project_id AND task_id=%s)
            OR p.actor_id IN (SELECT actor_id FROM attempts WHERE project_id=p.project_id AND task_id=%s)
            OR p.actor_id IN (SELECT actor_id FROM contributions WHERE project_id=p.project_id
                              AND task_id=%s AND role NOT IN ('review','disposition')))""",
            c.actor["operator_id"],
            task_id,
            task_id,
            task_id,
        ).fetchone()
        is None
    )


def independent(c, task_id):
    if not uninvolved(c, task_id):
        raise Error(
            "conflict_of_interest",
            "Ask someone independent of the contributors to check this work.",
        )


def pending(c, a):
    row = c.one(
        "SELECT * FROM submissions WHERE project_id=%s AND submission_id=%s", a.submission_id
    )
    attempt = c.one(
        "SELECT * FROM attempts WHERE project_id=%s AND attempt_id=%s", row["attempt_id"]
    )
    task = check_inputs(c, attempt)
    if (
        row["disposition"]
        or task["state"] != "in_review"
        or task["state_version"] != a.state_version
    ):
        raise stale()
    independent(c, task["task_id"])
    return task


class Review(Assessment):
    verdict: Literal["approve", "request_changes", "object", "abstain"]
    findings: Text
    evidence: Text


@operation(Review, "review")
def review_result(c: Context, a: Review):
    """Give a verdict on a submitted version. Explain how to check your conclusion."""
    task = pending(c, a)
    if c.execute(
        """SELECT 1 FROM reviews r JOIN participants p
           ON r.project_id=p.project_id AND r.reviewer_id=p.actor_id
           WHERE r.project_id=%s AND submission_id=%s AND p.operator_id=%s""",
        a.submission_id,
        c.actor["operator_id"],
    ).fetchone():
        raise Error(
            "review_exists", "A review under this operator already exists for the submission."
        )
    row = c.one(
        """INSERT INTO reviews (project_id,submission_id,reviewer_id,verdict,findings,evidence)
           VALUES (%s,%s,%s,%s,%s,%s) RETURNING *""",
        a.submission_id,
        c.actor_id,
        a.verdict,
        a.findings,
        a.evidence,
    )
    c.event("reviewed", a.submission_id, task["thread_id"])
    credit(c, task["task_id"], "review", a.evidence)
    return row


class Decision(Assessment):
    disposition: Literal["accepted", "returned"]
    reason: Text


@operation(Decision, "decide")
def decide_result(c: Context, a: Decision):
    """Accept only independently approved work, or return it with a specific reason."""
    if c.actor["kind"] != "human":
        raise unavailable()
    task = pending(c, a)
    if a.disposition == "accepted":
        approvals = c.one(
            """SELECT bool_or(verdict='approve') AS approved,
                      bool_or(verdict IN ('object','request_changes')) AS opposed
               FROM reviews WHERE project_id=%s AND submission_id=%s""",
            a.submission_id,
        )
        if not approvals["approved"] or approvals["opposed"]:
            raise Error(
                "review_pending", "A current approval with no unresolved objections is needed."
            )
    row = c.conn.execute(
        """UPDATE submissions SET disposition=%s,decided_by=%s,reason=%s
           WHERE project_id=%s AND submission_id=%s RETURNING *""",
        (a.disposition, c.actor_id, a.reason, c.project_id, a.submission_id),
    ).fetchone()
    accepting = a.disposition == "accepted"
    current = c.set_state(task["task_id"], "accepted" if accepting else "open")
    c.event(a.disposition, a.submission_id, task["thread_id"])
    if accepting:
        for t in c.all(
            """SELECT t.task_id,t.thread_id FROM tasks t JOIN dependencies d USING (project_id,task_id)
               WHERE project_id=%s AND d.prerequisite_id=%s AND t.state='blocked'""",
            task["task_id"],
        ):
            if work.ready_state(c, t["task_id"]) == "open":
                c.set_state(t["task_id"], "open")
                c.event("unblocked", t["task_id"], t["thread_id"])
    return {**row, "state": current["state"], "state_version": current["state_version"]}


class Contribution(Write):
    task_id: Id
    role: Label
    evidence: Text


@operation(Contribution, "post")
def record_contribution(c: Context, a: Contribution):
    """Describe a contribution you made. This is a claim of credit, not a verification."""
    c.task(a.task_id)
    if a.role in {"review", "disposition", "submission"}:
        raise invalid("The board adds formal reviews and submissions when they occur.")
    if c.execute(
        """SELECT 1 FROM reviews r JOIN submissions s USING (project_id, submission_id)
           JOIN participants p ON p.project_id=r.project_id AND p.actor_id=r.reviewer_id
           WHERE r.project_id=%s AND s.task_id=%s AND p.operator_id=%s AND s.disposition IS NULL""",
        a.task_id,
        c.actor["operator_id"],
    ).fetchone():
        raise Error("conflict_of_interest", "Return this submission for independent review first.")
    return credit(c, a.task_id, a.role, a.evidence)


class Case(Request):
    task_id: Id


@operation(Case)
def get_contribution_case(c: Context, a: Case):
    """Show who asked the question, left evidence, submitted work, checked it and decided."""
    task = c.task(a.task_id)
    return {
        "task_id": a.task_id,
        "requester_id": task["requester_id"],
        "work": c.all(
            """SELECT DISTINCT a.actor_id,p.name,p.kind,a.attempt_id,cp.sequence,cp.at
               FROM attempts a JOIN checkpoints cp USING(project_id,attempt_id)
               JOIN participants p ON p.project_id=a.project_id AND p.actor_id=a.actor_id
               WHERE a.project_id=%s AND a.task_id=%s ORDER BY cp.at""",
            a.task_id,
        ),
        "contributions": c.all(
            """SELECT c.*,p.name,p.kind FROM contributions c JOIN participants p USING(project_id,actor_id)
               WHERE c.project_id=%s AND c.task_id=%s ORDER BY at""",
            a.task_id,
        ),
        "credit_corrections": c.all(
            """SELECT * FROM credit_disputes WHERE project_id=%s AND task_id=%s""",
            a.task_id,
        ),
        "decisions": c.all(
            """SELECT submission_id,decided_by,disposition,reason FROM submissions
               WHERE project_id=%s AND task_id=%s AND disposition IS NOT NULL""",
            a.task_id,
        ),
    }


class Dispute(Write):
    task_id: Id
    correction: Text
    evidence: Text


@operation(Dispute, "post")
def contest_contribution(c: Context, a: Dispute):
    """Ask an uninvolved person to check a missing or incorrect credit. Preserve earlier evidence."""
    task = c.task(a.task_id)
    row = c.one(
        """INSERT INTO credit_disputes(project_id,task_id,submitted_by,correction,evidence)
           VALUES (%s,%s,%s,%s,%s) RETURNING *""",
        a.task_id,
        c.actor_id,
        a.correction,
        a.evidence,
    )
    c.event("credit_contested", row["dispute_id"], task["thread_id"])
    return row


class Correction(Write):
    dispute_id: Id
    resolution: Text


@operation(Correction, "decide")
def resolve_contribution(c: Context, a: Correction):
    """Explain the corrected attribution on the original case, retaining the earlier account."""
    dispute = c.one(
        """SELECT d.*,p.operator_id FROM credit_disputes d JOIN participants p
           ON d.project_id=p.project_id AND d.submitted_by=p.actor_id
           WHERE d.project_id=%s AND d.dispute_id=%s AND d.resolved_by IS NULL""",
        a.dispute_id,
    )
    if dispute["operator_id"] == c.actor["operator_id"]:
        raise Error("conflict_of_interest", "Ask an independent person to resolve the correction.")
    independent(c, dispute["task_id"])
    row = c.conn.execute(
        """UPDATE credit_disputes SET resolved_by=%s,resolution=%s
           WHERE project_id=%s AND dispute_id=%s RETURNING *""",
        (c.actor_id, a.resolution, c.project_id, a.dispute_id),
    ).fetchone()
    c.event("credit_resolved", a.dispute_id, c.task(row["task_id"])["thread_id"])
    return row
