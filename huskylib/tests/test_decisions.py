import pytest

from board.core import Error
from examples.clients import control
from tests.test_handoff import checkpoint, submit


def test_ruling_changes_only_linked_work(team):
    first, dependent, unrelated = team.task(), team.task(), team.task()
    question = team.write(
        "Mina",
        "request_decision",
        thread_id=first["thread_id"],
        question="Choose an edition",
        alternatives="First or second",
        evidence="References differ",
    )
    q = question["question_id"]
    team.write("Pip", "respond_to_request", question_id=q, body="I recommend the first.")
    for t, link in [
        (first, {"question_id": q}),
        (dependent, {"prerequisite_id": first["task_id"]}),
    ]:
        status = team.write("Mina", "add_dependency", task_id=t["task_id"], state_version=1, **link)
        assert status["state"] == "blocked"
    assert team("Pip", "resume_agent")["questions"][0]["revision"] == 0

    def rule(v, actor="Mentor"):
        return team.write(
            actor,
            "decide_question",
            question_id=q,
            expected_revision=v,
            answer=f"Use edition {v + 1}",
            reason="The citation refers to that edition.",
        )

    with pytest.raises(Error, match="uninvolved"):
        rule(0, "Mina")
    rule(0)

    def task(t):
        return team("Jun", "get_handoff", task_id=t["task_id"])["task"]

    assert task(first)["state"] == "open" and task(dependent)["state"] == "blocked"
    trial = team.claim(task(first))
    assert trial["inputs"] == {f"decision:{q}": 1}
    checkpoint(team, "Pip", trial)
    result = submit(team, "Pip", trial)
    args = {"submission_id": result["submission_id"], "state_version": result["state_version"]}
    team.write(
        "Mentor",
        "review_result",
        **args,
        verdict="approve",
        findings="Verified",
        evidence="Page 12",
    )
    team.write("Mentor", "decide_result", **args, disposition="accepted", reason="Verified")
    downstream = team.claim(task(dependent), "Jun")
    checkpoint(team, "Jun", downstream)
    assert rule(1)["tasks_to_recheck"] == 2
    assert task(first)["state"] == "open"
    assert task(first)["decisions"][0]["answer"] == "Use edition 2"
    assert task(unrelated)["state_version"] == 1
    with pytest.raises(Error, match="changed"):
        submit(team, "Jun", downstream)
    handoff = team.write("Jun", "release_claim", **control(downstream), checkpoint_sequence=1)
    assert handoff["state"] == "blocked"
    result = team("Mina", "read_thread", thread_id=first["thread_id"])
    assert result["submissions"][0]["disposition"] == "accepted"
    assert len(result["questions"][0]["rulings"]) == 2
    assert len(result["questions"][0]["replies"]) == 1
    with pytest.raises(Error, match="changed"):
        rule(1)


def test_superseded_input_prevents_old_approval(team):
    task = team.task()
    claim = team.claim(task)
    question = team.write(
        "Pip",
        "request_decision",
        thread_id=task["thread_id"],
        question="Which version",
        alternatives="Old or new",
        evidence="Two versions",
    )
    q = question["question_id"]
    from examples.rehearse import software_comparison

    team.write(
        "Pip",
        "checkpoint_and_release",
        **control(claim),
        question_id=q,
        previous_sequence=0,
        evidence=software_comparison(False),
    )
    for revision in (0, 1):
        team.write(
            "Mentor",
            "decide_question",
            question_id=q,
            answer=str(revision),
            reason="Updated",
            expected_revision=revision,
        )
        if revision == 0:
            task = team("Jun", "get_handoff", task_id=task["task_id"])["task"]
            trial = team.claim(task, "Jun")
            checkpoint(team, "Jun", trial)
            submission = submit(team, "Jun", trial)
    with pytest.raises(Error, match="changed"):
        team.write(
            "Mentor",
            "decide_result",
            submission_id=submission["submission_id"],
            state_version=submission["state_version"],
            disposition="accepted",
            reason="Old basis",
        )
    assert (
        team("Pip", "read_thread", thread_id=task["thread_id"])["submissions"][0]["disposition"]
        == "superseded"
    )


def test_correction_preserves_prior_credits(team):
    task = team.task()
    team.write(
        "Pip", "record_contribution", task_id=task["task_id"], role="Preparation", evidence="Scan A"
    )
    dispute = team.write(
        "Mina",
        "contest_contribution",
        task_id=task["task_id"],
        correction="Add the original reference from Jun.",
        evidence="Post 9",
    )
    team.write(
        "Mentor",
        "resolve_contribution",
        dispute_id=dispute["dispute_id"],
        resolution="Jun found the passage. Pip prepared the scan.",
    )
    case = team("Pip", "get_contribution_case", task_id=task["task_id"])
    assert case["contributions"][0]["name"] == "Pip"
    assert "Jun" in case["credit_corrections"][0]["resolution"]
