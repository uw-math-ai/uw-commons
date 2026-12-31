"""Runner minutes, bounded investigations and deliberate human actions."""

from datetime import timedelta
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field, PositiveInt

from .core import Context, Error, Id, Request, Text, Write, invalid, operation, stale, unavailable


class Personal(BaseModel):
    model_config = ConfigDict(extra="forbid")
    source: Literal["operator"]


class Funded(BaseModel):
    model_config = ConfigDict(extra="forbid")
    source: Literal["project"]
    unit: Literal["runner_minute"]
    allocation_id: Id
    amount: int = Field(ge=0, le=1000000, description="New minutes. Use 0 to resume reserved work.")


Funding = Personal | Funded


def balances(c):
    return c.all(
        """SELECT a.allocation_id,a.purpose,a.minutes,
                  coalesce(sum(r.used),0) AS used,
                  coalesce(sum(r.minutes) FILTER (WHERE r.used IS NULL),0) AS held,
                  a.minutes-coalesce(sum(coalesce(r.used,r.minutes)),0) AS free
           FROM allocations a
           LEFT JOIN investigations i USING (project_id,allocation_id)
           LEFT JOIN tasks t USING (project_id,investigation_id)
           LEFT JOIN reservations r USING (project_id,task_id)
           WHERE a.project_id=%s GROUP BY a.project_id,a.allocation_id ORDER BY a.purpose"""
    )


def investigation(c, a, *, exploration):
    if a.investigation_id:
        if a.planned_minutes:
            raise invalid("A related task shares the existing allowance.")
        row = c.one(
            """SELECT i.*,p.purpose FROM investigations i LEFT JOIN allocations p
               USING (project_id,allocation_id) WHERE i.project_id=%s AND investigation_id=%s""",
            a.investigation_id,
        )
        if row["purpose"] == "planned":
            if exploration:
                raise invalid("Claim the planned task instead of starting another experiment.")
            c.require("lead")
        return row
    allocation_id = None
    limit = a.planned_minutes
    if exploration:
        if limit:
            raise invalid("The project sets the initial allowance for a small experiment.")
        if c.execute(
            """SELECT 1 FROM investigations WHERE project_id=%s
               AND lower(question)=lower(%s)""",
            a.goal,
        ).fetchone():
            raise invalid("Link this test to the earlier investigation of this question.")
        purpose = "exploration"
    elif limit:
        c.require("lead")
        purpose = "planned"
    else:
        purpose = None
    if purpose:
        allocation = next(b for b in balances(c) if b["purpose"] == purpose)
        allocation_id = allocation["allocation_id"]
        if exploration:
            limit = allocation["minutes"] // 10
        elif limit > allocation["minutes"]:
            raise invalid("The planned limit exceeds the project's allocation.")
    return c.one(
        """INSERT INTO investigations (project_id,allocation_id,question,stop_when,initial_limit)
           VALUES (%s,%s,%s,%s,%s) RETURNING *""",
        allocation_id,
        a.goal,
        a.stop_when,
        limit,
    )


def for_task(c, task_id):
    return {
        "reservations": c.all(
            """SELECT reservation_id,minutes,request_id FROM reservations
               WHERE project_id=%s AND task_id=%s AND used IS NULL ORDER BY created_at""",
            task_id,
        ),
        "jobs": c.all(
            """SELECT job_id,reservation_id,state,deadline FROM jobs
               WHERE project_id=%s AND task_id=%s AND state IN ('authorized','running','stopping')""",
            task_id,
        ),
    }


def settle_unused(c, task_id):
    c.execute(
        """UPDATE reservations r SET settled_at=clock_timestamp(), used=0
           WHERE project_id=%s AND task_id=%s AND used IS NULL AND NOT EXISTS
              (SELECT 1 FROM jobs j WHERE j.project_id=r.project_id
               AND j.reservation_id=r.reservation_id)""",
        task_id,
    )


def allowances(c, task):
    return c.one(
        """SELECT i.initial_limit,i.allocation_id,
              coalesce(sum(r.minutes) FILTER (WHERE r.request_id IS NULL),0) AS initial,
              coalesce(sum(r.minutes) FILTER (WHERE r.request_id IS NOT NULL),0) AS extended
           FROM investigations i JOIN tasks t USING (project_id,investigation_id)
           LEFT JOIN reservations r USING (project_id,task_id)
           WHERE i.project_id=%s AND i.investigation_id=%s
           GROUP BY i.project_id,i.investigation_id""",
        task["investigation_id"],
    )


def commit_minutes(c, task, allocation_id, minutes, request_id=None):
    allocation = next(b for b in balances(c) if b["allocation_id"] == allocation_id)
    if minutes > allocation["free"]:
        raise Error("budget_exhausted", "There are too few uncommitted minutes for this request.")
    return c.one(
        """INSERT INTO reservations (project_id,task_id,minutes,request_id)
           VALUES (%s,%s,%s,%s) RETURNING reservation_id,minutes""",
        task["task_id"],
        minutes,
        request_id,
    )


def reserve(c, task, funding):
    existing = for_task(c, task["task_id"])
    if isinstance(funding, Personal):
        if existing["reservations"]:
            raise invalid("Resume the existing project reservation before using other resources.")
        return
    c.require("spend")
    funding_state = allowances(c, task)
    if funding_state["allocation_id"] != funding.allocation_id:
        raise unavailable()
    if funding.amount == 0:
        if not existing["reservations"]:
            raise invalid("There are no existing minutes to reuse.")
        return
    if existing["jobs"]:
        raise Error("job_unconfirmed", "Check the existing run before reserving more minutes.")
    if funding.amount + funding_state["initial"] > funding_state["initial_limit"]:
        raise Error(
            "budget_exhausted", "The investigation has reached its initial limit. Ask a lead."
        )
    commit_minutes(c, task, funding.allocation_id, funding.amount)


class Extension(Write):
    task_id: Id
    minutes: int = Field(gt=0, le=1000000)
    purpose: Text
    evidence: Text


@operation(Extension, "work")
def request_extension(c: Context, a: Extension):
    """Ask a human lead for more runner minutes. The request reserves nothing."""
    c.active()
    task = c.task(a.task_id)
    if (
        task["state"] not in ("claimed", "open", "blocked")
        or not allowances(c, task)["allocation_id"]
    ):
        raise invalid("Choose an unfinished task with an allocation.")
    row = c.one(
        """INSERT INTO extensions
           (project_id,task_id,requester_id,minutes,purpose,evidence,terms_revision,task_version,project_revision,expires_at)
           VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s,%s) RETURNING *""",
        a.task_id,
        c.actor_id,
        a.minutes,
        a.purpose,
        a.evidence,
        task["terms_revision"],
        task["state_version"],
        c.project["revision"],
        min(c.now + timedelta(days=1), c.project["ends_at"]),
    )
    c.event("extension_requested", row["request_id"], task["thread_id"])
    return row


class Answer(Write):
    request_id: Id
    minutes: PositiveInt
    expected_free: int = Field(ge=0)
    reason: Text


def resolve(c, a, approve):
    request = c.one("SELECT * FROM extensions WHERE project_id=%s AND request_id=%s", a.request_id)
    task = c.task(request["task_id"])
    if (
        request["approved"] is not None
        or request["minutes"] != a.minutes
        or request["expires_at"] <= c.now
    ):
        raise stale()
    if task["state"] not in ("claimed", "open", "blocked") or (
        request["terms_revision"] != task["terms_revision"]
        or request["task_version"] != task["state_version"]
        or request["project_revision"] != c.project["revision"]
    ):
        raise stale()
    if c.execute(
        """SELECT 1 FROM participants p WHERE p.project_id=%s AND p.operator_id=%s
           AND (p.actor_id IN (%s,%s) OR EXISTS (
              SELECT 1 FROM attempts a JOIN tasks t USING (project_id,task_id)
              WHERE a.project_id=p.project_id AND t.investigation_id=%s AND a.actor_id=p.actor_id
           ))""",
        c.actor["operator_id"],
        request["requester_id"],
        task["requester_id"],
        task["investigation_id"],
    ).fetchone():
        raise Error("conflict_of_interest", "Refer this request to an uninvolved human lead.")
    result = {
        "request_id": a.request_id,
        "approved": approve,
        "task_id": task["task_id"],
        "reason": a.reason,
        "decided_by": c.actor_id,
        "decided_at": c.now,
    }
    if approve:
        c.active()
        limits = allowances(c, task)
        if (
            a.minutes > c.actor["per_request"]
            or a.minutes + limits["extended"] > c.actor["per_investigation"]
        ):
            raise Error("budget_exhausted", "This exceeds the lead’s authority.")
        pool = next(b for b in balances(c) if b["allocation_id"] == limits["allocation_id"])
        if pool["free"] != a.expected_free:
            raise stale()
        result.update(commit_minutes(c, task, limits["allocation_id"], a.minutes, a.request_id))
    c.conn.execute(
        """UPDATE extensions SET decided_by=%s, approved=%s, reason=%s
           WHERE project_id=%s AND request_id=%s""",
        (c.actor_id, approve, a.reason, c.project_id, a.request_id),
    )
    c.event(
        "extension_approved" if approve else "extension_declined", a.request_id, task["thread_id"]
    )
    return result


@operation(Answer, "lead")
def confirm_change(c: Context, a: Answer):
    """Approve the stated extension as a human lead after checking the available balance."""
    return resolve(c, a, True)


@operation(Answer, "lead")
def decline_change(c: Context, a: Answer):
    """Decline a request for runner minutes and explain the reason."""
    return resolve(c, a, False)


class Hold(Write):
    action: Literal["pause", "stop"]
    reason: Text
    project_revision: PositiveInt


@operation(Hold, "lead")
def place_hold(c: Context, a: Hold):
    """Pause new work or request cancellation of all outstanding jobs as well."""
    if c.project["revision"] != a.project_revision:
        raise stale()
    hold = c.one(
        """INSERT INTO holds (project_id,action,reason,placed_by)
           VALUES (%s,%s,%s,%s) RETURNING *""",
        a.action,
        a.reason,
        c.actor_id,
    )
    if a.action == "stop":
        c.execute(
            """UPDATE jobs SET state='stopping' WHERE project_id=%s
               AND state IN ('authorized','running')"""
        )
    c.execute("UPDATE projects SET revision=revision+1 WHERE project_id=%s")
    c.event("hold_placed", hold["hold_id"])
    return hold


class Lift(Write):
    hold_id: Id


@operation(Lift, "lead")
def lift_hold(c: Context, a: Lift):
    """Remove one hold you placed. Other holds and pending stops remain in force."""
    row = c.conn.execute(
        """UPDATE holds SET lifted_at=clock_timestamp(),lifted_by=%s
           WHERE project_id=%s AND hold_id=%s AND placed_by=%s AND lifted_at IS NULL RETURNING *""",
        (c.actor_id, c.project_id, a.hold_id, c.actor_id),
    ).fetchone()
    if not row:
        raise unavailable()
    c.execute("UPDATE projects SET revision=revision+1 WHERE project_id=%s")
    c.event("hold_lifted", a.hold_id)
    return row


class Launch(Write):
    attempt_id: Id
    session_id: Id
    control_revision: PositiveInt
    reservation_id: Id


@operation(Launch, "run")
def authorize_launch(c: Context, a: Launch):
    """Issue one job reference to the trusted runner. Never execute client commands."""
    c.active()
    row = c.one(
        """SELECT r.minutes,t.task_id,t.thread_id,i.stop_when,g.expires_at
           FROM reservations r JOIN tasks t USING (project_id,task_id)
           JOIN investigations i USING (project_id,investigation_id)
           JOIN attempts a USING (project_id,task_id)
           JOIN sessions s USING (project_id,session_id,actor_id)
           JOIN grants g USING (project_id,actor_id,grant_id)
           WHERE r.project_id=%s AND r.reservation_id=%s AND r.used IS NULL
           AND a.attempt_id=%s AND a.outcome IS NULL AND a.project_funded AND NOT a.inputs_changed AND a.session_id=%s AND a.control_revision=%s
           AND 'spend'=ANY(g.permissions) AND g.revoked_at IS NULL AND g.expires_at>%s""",
        a.reservation_id,
        a.attempt_id,
        a.session_id,
        a.control_revision,
        c.now,
    )
    if c.execute(
        """SELECT 1 FROM jobs WHERE project_id=%s AND
           (reservation_id=%s OR state IN ('authorized','running','stopping'))""",
        a.reservation_id,
    ).fetchone():
        raise Error("job_unconfirmed", "The existing job needs to be reconciled first.")
    deadline = min(
        c.project["ends_at"],
        row["expires_at"],
        c.actor["expires_at"],
        c.now + timedelta(minutes=row["minutes"]),
    )
    job = c.one(
        """INSERT INTO jobs
           (project_id,task_id,attempt_id,reservation_id,host_id,control_revision,state,deadline)
           VALUES (%s,%s,%s,%s,%s,%s,'authorized',%s) RETURNING *""",
        row["task_id"],
        a.attempt_id,
        a.reservation_id,
        c.actor_id,
        a.control_revision,
        deadline,
    )
    c.event("authorized", job["job_id"], row["thread_id"])
    return {**job, "stop_when": row["stop_when"]}


class JobRead(Request):
    job_id: Id


@operation(JobRead)
def get_job(c: Context, a: JobRead):
    """Check the host’s last confirmed state and deadline before resuming work."""
    return c.one(
        """SELECT j.*,r.used,r.minutes FROM jobs j JOIN reservations r
           USING (project_id,reservation_id) WHERE project_id=%s AND job_id=%s""",
        a.job_id,
    )


class Report(Write):
    job_id: Id
    state: Literal["running", "finished", "failed", "canceled"]
    used: int | None = Field(default=None, ge=0, le=1000000)


@operation(Report, "run")
def report_job_status(c: Context, a: Report):
    """Report a start or settle actual runner minutes once, including after expiry or stop."""
    job = get_job(c, a)
    if job["host_id"] != c.actor_id:
        raise unavailable()
    if job["used"] is not None:
        raise stale()
    if a.state == "running":
        if a.used is not None or job["state"] != "authorized" or c.now >= job["deadline"]:
            raise stale()
        c.active()
        # A delayed launch must still belong to the session that authorized it.
        # A running job can outlive that session and is settled separately.
        if not c.execute(
            """SELECT 1 FROM attempts a JOIN sessions s USING (project_id,actor_id,session_id)
               JOIN grants g USING (project_id,actor_id,grant_id)
               WHERE a.project_id=%s AND a.attempt_id=%s AND a.control_revision=%s
               AND a.outcome IS NULL AND NOT a.inputs_changed AND a.project_funded
               AND g.revoked_at IS NULL AND g.expires_at>%s AND 'spend'=ANY(g.permissions)""",
            job["attempt_id"],
            job["control_revision"],
            c.now,
        ).fetchone():
            raise stale()
    else:
        if a.used is None or a.used > job["minutes"]:
            raise invalid("Report measured minutes within the reservation. Escalate any overrun.")
        c.conn.execute(
            """UPDATE reservations SET used=%s,settled_at=clock_timestamp()
               WHERE project_id=%s AND reservation_id=%s""",
            (a.used, c.project_id, job["reservation_id"]),
        )
    c.conn.execute(
        "UPDATE jobs SET state=%s WHERE project_id=%s AND job_id=%s",
        (a.state, c.project_id, a.job_id),
    )
    c.event("job_" + a.state, a.job_id, c.task(job["task_id"])["thread_id"])
    return get_job(c, a)


class Change(Request):
    request_id: Id


@operation(Change, "lead", moderator_view=True)
def preview_change(c: Context, a: Change):
    """Read the requested extension, affected work, available balance and lead's limits."""
    if "moderate" in c.actor["permissions"]:
        from .channels.common import related_request

        request = related_request(c, a.request_id)
        task = c.task(request["task_id"])
        current = (
            request["approved"] is None
            and request["expires_at"] > c.now
            and request["terms_revision"] == task["terms_revision"]
            and request["task_version"] == task["state_version"]
            and request["project_revision"] == c.project["revision"]
        )
        return {
            "request": request,
            "task": {k: task[k] for k in ("task_id", "state", "goal")},
            "current": current,
            "restricted": True,
            "expected_free": None,
            "allocation": {},
            "holds": [{"action": x["action"]} for x in c.holds()],
            "reservations": [],
            "jobs": [],
        }
    request = c.one("SELECT * FROM extensions WHERE project_id=%s AND request_id=%s", a.request_id)
    task = c.task(request["task_id"])
    limits = allowances(c, task)
    pool = next(b for b in balances(c) if b["allocation_id"] == limits["allocation_id"])
    current = (
        request["approved"] is None
        and request["expires_at"] > c.now
        and request["terms_revision"] == task["terms_revision"]
        and request["task_version"] == task["state_version"]
        and request["project_revision"] == c.project["revision"]
    )
    return {
        "request": request,
        "task": task,
        "current": current,
        "holds": c.holds(),
        "allocation": pool,
        "expected_free": pool["free"],
        "free_after_approval": pool["free"] - request["minutes"] if current else None,
        "per_request": c.actor["per_request"],
        "remaining_for_investigation": max(0, c.actor["per_investigation"] - limits["extended"]),
        **for_task(c, task["task_id"]),
    }
