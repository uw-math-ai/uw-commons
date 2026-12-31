from concurrent.futures import ThreadPoolExecutor
from threading import Barrier

import pytest

from board import admin
from board.core import Error
from examples.clients import control
from examples.rehearse import software_comparison


def race(left, right):
    ready = Barrier(2, timeout=10)

    def start(request):
        ready.wait()
        try:
            return request()
        except Error as exc:
            return exc.code

    with ThreadPoolExecutor(max_workers=2) as pool:
        return list(pool.map(start, [left, right]))


def assert_loser(results, code):
    assert len([r for r in results if isinstance(r, dict)]) == 1
    assert code in results
    return next(r for r in results if isinstance(r, dict))


def checkpoint(team, worker, claim):
    return team.write(
        worker,
        "checkpoint",
        **control(claim),
        previous_sequence=0,
        evidence=software_comparison(False),
    )


def submit(team, worker, claim):
    return team.write(
        worker,
        "submit_result",
        **control(claim),
        terms_revision=claim["terms_revision"],
        inputs=claim["inputs"],
        checkpoint_sequence=1,
        answer="Compared both passages.",
    )


def expire(team, claim):
    with team.connect() as conn:
        conn.execute(
            "UPDATE attempts SET expires_at=clock_timestamp() WHERE attempt_id=%s",
            (claim["attempt_id"],),
        )


def test_concurrent_claims(team):
    task = team.task()
    assert_loser(race(lambda: team.claim(task), lambda: team.claim(task, "Jun")), "already_claimed")
    assert team("Mina", "list_work")["tasks"][0]["state"] == "claimed"


def test_second_session_races_experiment(team):
    task = team.task()
    session = team.session("Pip")

    def explore():
        return team.write(
            "Pip",
            "start_experiment",
            thread_id=task["thread_id"],
            session_id=session,
            plan="Find source",
            goal="Check a different source",
            leave_to_requester="Interpretation",
            stop_when="Page found",
            acceptance="Page number",
            funding={"source": "operator"},
        )

    result = assert_loser(race(lambda: team.claim(task), explore), "capacity_full")
    assert len(team("Pip", "resume_agent")["attempts"]) == 1
    assert len(team("Pip", "list_work")["tasks"]) == (
        1 if task["task_id"] == result["task_id"] else 2
    )


def test_transfer_and_grant_revocation(team):
    claim = team.claim(team.task())
    checkpoint(team, "Pip", claim)
    other = team.session("Pip")
    with pytest.raises(Error, match="unavailable"):
        team.write(
            "Pip", "transfer_attempt", **control(claim), target_session_id=team.session("Jun")
        )
    new = team.write("Pip", "transfer_attempt", **control(claim), target_session_id=other)
    assert new["control_revision"] == 2 and new["expires_at"] == claim["expires_at"]
    assert new["attempt_id"] == claim["attempt_id"]
    with pytest.raises(Error, match="Another session"):
        submit(team, "Pip", claim)
    with pytest.raises(Error, match="changed"):
        checkpoint(team, "Pip", new)
    with team.connect() as conn:
        admin.revoke(conn, team.people["Pip"]["grant_id"])
    with pytest.raises(Error, match="Sign in"):
        team("Pip", "get_attempt", attempt_id=new["attempt_id"])
    task = team("Jun", "resume_agent", task_id=claim["task_id"])["task"]
    assert task["state"] == "open" and task["latest_checkpoint"]["sequence"] == 1


def test_expiry_and_review(team):
    task = team.task()
    first = team.claim(task)
    checkpoint(team, "Pip", first)
    expire(team, first)
    next_task = team("Jun", "resume_agent", task_id=task["task_id"])["task"]
    assert next_task["latest_checkpoint"]["evidence"] == software_comparison(False)
    assert next_task["state_version"] == first["state_version"] + 1
    second = team.claim(next_task, "Jun")
    assert first["attempt_id"] != second["attempt_id"]
    with pytest.raises(Error, match="has ended"):
        submit(team, "Pip", first)
    checkpoint(team, "Jun", second)
    result = submit(team, "Jun", second)
    decision = {"submission_id": result["submission_id"], "state_version": result["state_version"]}
    review = {**decision, "verdict": "approve", "findings": "Page checked", "evidence": "Page 12"}
    for author in ("Mina", "Pip", "Jun", "Leo"):
        with pytest.raises(Error, match="independent"):
            team.write(author, "review_result", **review)
    with pytest.raises(Error, match="current approval"):
        team.write(
            "Mentor", "decide_result", **decision, disposition="accepted", reason="Looks fine"
        )
    team.write("Mentor", "review_result", **review)
    assert team("Pip", "list_work")["tasks"][0]["state"] == "in_review"
    with pytest.raises(Error, match="already exists"):
        team.write("Mentor", "review_result", **review)
    final = team.write(
        "Mentor", "decide_result", **decision, disposition="accepted", reason="Pages match"
    )
    assert final["state"] == "accepted"
    case = team("Pip", "get_contribution_case", task_id=task["task_id"])
    assert [e["name"] for e in case["work"]] == ["Pip", "Jun"]


def test_blocker_during_release_and_retry(team):
    t1 = team.task()
    t2 = team.task()
    claim = team.claim(t1)
    args = {
        **control(claim),
        "operation_id": "later",
        "previous_sequence": 0,
        "prerequisite_id": t2["task_id"],
        "evidence": software_comparison(False),
    }
    receipt = team.write("Pip", "checkpoint_and_release", **args)
    assert receipt["task"]["state"] == "blocked"
    with pytest.raises(Error, match="wait for each other"):
        team.write(
            "Mina",
            "add_dependency",
            task_id=t2["task_id"],
            state_version=t2["state_version"],
            prerequisite_id=t1["task_id"],
        )
    second = team.claim(t2, "Jun")
    checkpoint(team, "Jun", second)
    result = submit(team, "Jun", second)
    decision = {"submission_id": result["submission_id"], "state_version": result["state_version"]}
    team.write(
        "Mentor",
        "review_result",
        **decision,
        verdict="approve",
        findings="Agrees",
        evidence="Page 4",
    )
    team.write("Mentor", "decide_result", **decision, disposition="accepted", reason="Correct")
    current = team("Jun", "resume_agent", task_id=t1["task_id"])["task"]
    assert current["state"] == "open"
    next_claim = team.claim(current, "Jun")
    assert t2["task_id"] in next_claim["inputs"]
    assert team.write("Pip", "checkpoint_and_release", **args) == receipt
    assert team("Jun", "resume_agent")["attempts"][0]["attempt_id"] == next_claim["attempt_id"]


def test_cycle_is_rejected_when_two_writes_race(team):
    first, second = team.task(), team.task()

    def add(x, y):
        return team.write(
            "Mina",
            "add_dependency",
            task_id=x["task_id"],
            state_version=x["state_version"],
            prerequisite_id=y["task_id"],
        )

    assert_loser(race(lambda: add(first, second), lambda: add(second, first)), "invalid_request")


def test_concurrent_retry_commits_once(team):
    args = {"operation_id": "retry1", "body": "One proposal", "title": "Report"}

    def attempt():
        return team.write("Mina", "open_thread", **args)

    one, two = race(attempt, attempt)
    assert one == two
    assert len(team("Mina", "get_updates")["events"]) == 1
    with pytest.raises(Error, match="identifier"):
        team.write("Mina", "open_thread", **{**args, "body": "Another idea"})
    with team.connect() as conn:
        admin.revoke(conn, team.people["Mina"]["grant_id"])
    with pytest.raises(Error, match="Sign in"):
        attempt()
