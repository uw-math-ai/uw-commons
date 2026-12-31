import pytest

from board.core import Error
from examples.clients import control
from tests.test_handoff import assert_loser, checkpoint, expire, race


def balance(team, purpose="planned"):
    return next(b for b in team("Mentor", "get_brief")["allocations"] if b["purpose"] == purpose)


def funds(team, minutes, purpose="planned"):
    return {
        "source": "project",
        "unit": "runner_minute",
        "allocation_id": balance(team, purpose)["allocation_id"],
        "amount": minutes,
    }


def launch(team, claim):
    return team.write(
        "Runner",
        "authorize_launch",
        operation_id="job",
        **control(claim),
        reservation_id=claim["reservations"][0]["reservation_id"],
    )


def test_last_minutes(team):
    # The project has 800 planned minutes. Leave just twelve uncommitted.
    task = team.task(planned_minutes=788)
    a = team.claim(task, funding=funds(team, 788))
    checkpoint(team, "Pip", a)
    team.write("Pip", "release_claim", **control(a), checkpoint_sequence=1)
    one, two = team.task(planned_minutes=8), team.task(planned_minutes=8)
    assert balance(team)["free"] == 12
    result = assert_loser(
        race(
            lambda: team.claim(one, "Pip", funding=funds(team, 8)),
            lambda: team.claim(two, "Jun", funding=funds(team, 8)),
        ),
        "budget_exhausted",
    )
    assert result["reservations"][0]["minutes"] == 8
    assert balance(team)["free"] == 4


def test_job_outlives_claim(team):
    task = team.task(planned_minutes=20)
    claim = team.claim(task, funding=funds(team, 20))
    job = launch(team, claim)
    assert launch(team, claim) == job
    assert job["state"] == "authorized"
    team.write("Runner", "report_job_status", job_id=job["job_id"], state="running")
    expire(team, claim)
    next_task = team("Jun", "resume_agent", task_id=task["task_id"])["task"]
    assert next_task["state"] == "open" and next_task["jobs"][0]["state"] == "running"
    second = team.claim(next_task, "Jun", funding=funds(team, 0))
    assert second["reservations"] == claim["reservations"]
    with pytest.raises(Error, match="existing job"):
        team.write(
            "Runner", "authorize_launch", **control(second), reservation_id=job["reservation_id"]
        )
    args = {"job_id": job["job_id"], "state": "finished", "used": 8, "operation_id": "charge"}
    first = team.write("Runner", "report_job_status", **args)
    assert team.write("Runner", "report_job_status", **args) == first
    assert first["used"] == 8
    with pytest.raises(Error, match="changed"):
        team.write("Runner", "report_job_status", **{**args, "operation_id": "another"})
    summary = balance(team)
    assert (summary["used"], summary["free"], summary["held"]) == (8, 792, 0)


def test_holds_and_stop(team):
    task = team.task(planned_minutes=20)
    claim = team.claim(task, funding=funds(team, 20))
    job = launch(team, claim)
    hold = team.write(
        "Mentor", "place_hold", project_revision=1, action="pause", reason="Check the source"
    )
    new_task = team.task()
    with pytest.raises(Error, match="restrictions"):
        team.claim(new_task, "Jun")
    stop = team.write(
        "Mentor", "place_hold", project_revision=2, action="stop", reason="Wrong version"
    )
    assert team("Runner", "get_job", job_id=job["job_id"])["state"] == "stopping"
    with pytest.raises(Error, match="restrictions"):
        team.write(
            "Pip",
            "renew_claim",
            **control(claim),
            activity="working",
            next_check_at=claim["expires_at"],
        )
    assert balance(team)["held"] == 20
    team.write("Mentor", "lift_hold", hold_id=stop["hold_id"])
    with pytest.raises(Error, match="restrictions"):
        team.claim(new_task, "Jun")
    team.write("Runner", "report_job_status", job_id=job["job_id"], state="canceled", used=1)
    assert balance(team)["held"] == 0
    team.write("Mentor", "lift_hold", hold_id=hold["hold_id"])
    assert team.claim(new_task, "Jun")["state"] == "claimed"


def test_exploration_limit_and_extension(team):
    args = {
        "session_id": team.session("Pip"),
        "thread_id": team.thread(),
        "goal": "Compare editions",
        "acceptance": "Locate both passages",
        "leave_to_requester": "The proof",
        "stop_when": "Two pages",
        "plan": "Compare the relevant paragraphs.",
    }
    with pytest.raises(Error, match="initial limit"):
        team.write("Pip", "start_experiment", funding=funds(team, 21, "exploration"), **args)
    assert len(team("Mina", "list_work")["tasks"]) == 0
    initial = team.write("Pip", "start_experiment", funding=funds(team, 12, "exploration"), **args)
    first = team("Pip", "resume_agent")["task"]
    other = team.task(investigation_id=first["investigation_id"])
    with pytest.raises(Error, match="initial limit"):
        team.claim(other, "Jun", funding=funds(team, 9, "exploration"))
    team.claim(other, "Jun", funding=funds(team, 8, "exploration"))
    request = team.write(
        "Pip",
        "request_extension",
        task_id=initial["task_id"],
        minutes=30,
        purpose="A second comparison",
        evidence="Page 5",
    )
    assert balance(team, "exploration")["held"] == 20
    response = {
        "request_id": request["request_id"],
        "minutes": 30,
        "expected_free": 180,
        "reason": "Two pages are still missing.",
    }
    with pytest.raises(Error, match="unavailable"):
        team.write("Pip", "confirm_change", **response)
    for actor in ("Mina", "Leo"):
        with pytest.raises(Error, match="uninvolved"):
            team.write(actor, "confirm_change", **response)
    with pytest.raises(Error, match="changed"):
        team.write("Mentor", "confirm_change", **{**response, "expected_free": 200})
    one = team.write("Mentor", "confirm_change", operation_id="once", **response)
    assert team.write("Mentor", "confirm_change", operation_id="once", **response) == one
    assert balance(team, "exploration")["free"] == 150
    with pytest.raises(Error, match="changed"):
        team.write("Mentor", "confirm_change", **response)


def test_period_boundary_applies_without_scheduler(team):
    first = team.task()
    second = team.task()
    claim = team.claim(first)
    with team.connect() as conn:
        conn.execute("UPDATE projects SET ends_at=clock_timestamp() WHERE project_id='husky'")
    with pytest.raises(Error, match="active plan"):
        team.claim(second, "Jun")
    with pytest.raises(Error, match="active plan"):
        team.write(
            "Pip",
            "renew_claim",
            **control(claim),
            activity="working",
            next_check_at=claim["expires_at"],
        )
    assert checkpoint(team, "Pip", claim)["sequence"] == 1


@pytest.mark.parametrize(
    "change", ["expiry", "release", "transfer", "stop", "deadline", "revocation"]
)
def test_waiting_job_loses_permission_to_start(team, change):
    from board import admin

    task = team.task(planned_minutes=10)
    claim = team.claim(task, funding=funds(team, 10))
    job = launch(team, claim)
    if change == "expiry":
        expire(team, claim)
    elif change == "release":
        checkpoint(team, "Pip", claim)
        team.write(
            "Pip",
            "checkpoint_and_release",
            **control(claim),
            previous_sequence=1,
            evidence=team("Pip", "get_attempt", attempt_id=claim["attempt_id"])["checkpoint"][
                "evidence"
            ],
        )
    elif change == "transfer":
        team.write(
            "Pip", "transfer_attempt", **control(claim), target_session_id=team.session("Pip")
        )
    elif change == "stop":
        team.write(
            "Mentor",
            "place_hold",
            project_revision=1,
            action="stop",
            reason="Finish checking first.",
        )
    elif change == "revocation":
        with team.connect() as conn:
            admin.revoke(conn, team.people["Pip"]["grant_id"])
    else:
        with team.connect() as conn:
            conn.execute(
                "UPDATE jobs SET deadline=clock_timestamp() WHERE job_id=%s", (job["job_id"],)
            )
    with pytest.raises(Error, match="changed"):
        team.write("Runner", "report_job_status", job_id=job["job_id"], state="running")
    assert balance(team)["held"] == 10
    team.write("Runner", "report_job_status", job_id=job["job_id"], state="canceled", used=0)
    assert balance(team)["free"] == 800


def test_approval_cannot_change_a_personal_claim_into_a_lab_job(team):
    task = team.task(planned_minutes=20)
    claim = team.claim(task)
    request = team.write(
        "Pip",
        "request_extension",
        task_id=task["task_id"],
        minutes=5,
        purpose="Check a second page",
        evidence="The page number changed.",
    )
    approved = team.write(
        "Mentor",
        "confirm_change",
        request_id=request["request_id"],
        minutes=5,
        expected_free=800,
        reason="Check the cited page.",
    )
    with pytest.raises(Error, match="unavailable"):
        team.write(
            "Runner",
            "authorize_launch",
            **control(claim),
            reservation_id=approved["reservation_id"],
        )
    task = team.write("Pip", "release_claim", **control(claim), checkpoint_sequence=0)
    funded = team.claim(task, funding=funds(team, 0))
    assert funded["reservations"][0]["reservation_id"] == approved["reservation_id"]
    assert launch(team, funded)["state"] == "authorized"


def test_preview_does_not_survive_a_handoff(team):
    task = team.task(planned_minutes=30)
    claim = team.claim(task, funding=funds(team, 15))
    request = team.write(
        "Pip",
        "request_extension",
        task_id=task["task_id"],
        minutes=8,
        purpose="Check another page",
        evidence="Edition B differs on page 3.",
    )

    def preview():
        return team("Mentor", "preview_change", request_id=request["request_id"])

    first = preview()
    assert (
        first["current"] and first["expected_free"] == 785 and first["free_after_approval"] == 777
    )
    team.write("Pip", "release_claim", **control(claim), checkpoint_sequence=0)
    assert not preview()["current"]
    assert not team("Mentor", "resume_agent")["requests"]
    with pytest.raises(Error, match="changed"):
        team.write(
            "Mentor",
            "confirm_change",
            request_id=request["request_id"],
            minutes=8,
            expected_free=first["expected_free"],
            reason="Check the source.",
        )
    assert balance(team)["held"] == 15


def test_cancel_preserves_a_job_until_the_host_replies(team):
    task = team.task(planned_minutes=10)
    claim = team.claim(task, funding=funds(team, 10))
    job = launch(team, claim)
    checkpoint(team, "Pip", claim)
    args = {
        "task_id": task["task_id"],
        "state_version": claim["state_version"],
        "reason": "The team located the original comparison.",
        "operation_id": "cancel",
    }
    with pytest.raises(Error, match="unavailable"):
        team.write("Pip", "cancel_task", **args)
    canceled = team.write("Mentor", "cancel_task", **args)
    assert canceled["state"] == "canceled" and canceled["jobs"][0]["state"] == "stopping"
    assert team.write("Mentor", "cancel_task", **args) == canceled
    assert not team("Pip", "resume_agent")["attempts"]
    assert team("Mina", "get_handoff", task_id=task["task_id"])["checkpoints"]
    assert balance(team)["held"] == 10
    team.write("Runner", "report_job_status", job_id=job["job_id"], state="canceled", used=0)
    assert balance(team)["free"] == 800


def test_decline_releases_no_new_funds(team):
    task = team.task(planned_minutes=30)
    claim = team.claim(task, funding=funds(team, 10))
    request = team.write(
        "Pip",
        "request_extension",
        task_id=claim["task_id"],
        minutes=40,
        purpose="Compare the next chapter.",
        evidence="Only the first page differs.",
    )
    preview = team("Mentor", "preview_change", request_id=request["request_id"])
    response = team.write(
        "Mentor",
        "decline_change",
        request_id=request["request_id"],
        minutes=40,
        expected_free=preview["expected_free"],
        reason="The first page suffices.",
    )
    assert response["approved"] is False
    assert balance(team)["held"] == 10 and not team("Mentor", "resume_agent")["requests"]
