from datetime import UTC, datetime, timedelta

import pytest

from board.core import Error
from tests.channel import Channel
from tests.test_handoff import checkpoint, submit


def test_correction_after_restart_uses_the_latest_version(team):
    ch = Channel(team)
    ch.review()
    initial = team.write("Mina", "post", thread_id=ch.thread, body="The claim is on page 16.")
    assert not ch.read("get_moderator_clock")["due"]
    first = team.write(
        "Leo", "post", thread_id=ch.thread, corrects=initial["post_id"], body="Probably page 61."
    )
    ch.review()
    assert ch.read()["deliveries"]
    team.write(
        "Leo", "post", thread_id=ch.thread, corrects=first["post_id"], body="Use page 60 instead."
    )
    ch.review()
    assert ch.send()["status"] == "superseded"
    text = ch.send()["text"]
    assert "page 60" in text and "page 61" in text and "recheck" in text
    assert len(ch.read()["posts"]) == 1
    assert not ch.claim()


def test_only_a_significant_finding_merits_an_announcement(team):
    task = team.task()
    ch = Channel(team, sources=[task["thread_id"]])
    ch.review()
    attempt = team.claim(task)
    checkpoint(team, "Pip", attempt)
    report = submit(team, "Pip", attempt)
    target = {k: report[k] for k in ("submission_id", "state_version")}
    team.write(
        "Jun",
        "review_result",
        **target,
        verdict="approve",
        findings="Agrees with the scan.",
        evidence="Page 2.",
    )
    accepted = team.write(
        "Mentor", "decide_result", **target, disposition="accepted", reason="Independent check."
    )
    ch.review()
    assert not ch.claim()
    args = {
        "submission_id": report["submission_id"],
        "state_version": accepted["state_version"],
        "task_id": task["task_id"],
        "significance": "The team can now proceed to the next chapter.",
    }
    with pytest.raises(Error, match="unavailable"):
        team.write("Pip", "announce_finding", **args)
    team.write("Mentor", "announce_finding", **args)
    assert team.write("Mentor", "announce_finding", **args)["status"] == "already_recorded"
    ch.review()
    reply = ch.send()
    assert reply["reply_to"] is None
    assert "next chapter" in reply["text"] and "accepted" in reply["text"]
    assert not ch.claim()


def test_quiet_hours_deadlines_and_still_open_promises(team):
    ch = Channel(team, urgent=True)
    ch.sql("""UPDATE discord_connections SET quiet_start=(now() AT TIME ZONE 'UTC'-interval '1 hour')::time,
           quiet_end=(now() AT TIME ZONE 'UTC'+interval '1 hour')::time""")
    ch.say("Please check the first edition.")
    ch.review()
    assert not ch.claim()
    ch.say("Urgent. Pause new work.", mid="102")
    ch.review()
    assert ch.send()["reply_to"] == "102"
    assert not ch.claim()
    ch.sql("UPDATE discord_connections SET quiet_start=NULL,quiet_end=NULL")
    ch.send()
    ch.sql("UPDATE discord_promises SET due_at=now()")
    ch.review()
    assert "still waiting" in ch.send()["text"]
    (promise,) = ch.read()["promises"]
    assert datetime.fromisoformat(promise["due_at"]) > datetime.now(UTC) + timedelta(hours=5)
    assert not ch.claim()


def test_lead_rotation_and_unanswered_call(team):
    ch = Channel(team)
    ch.say("Please find the scanned copy.")
    ch.review()
    ch.send()
    ch.sql("UPDATE calls SET revisit_at=now()")
    ch.review()
    lease = ch.claim()
    assert "Mentor" in ch.read("prepare_delivery", **lease)["text"]
    ch.sql("""UPDATE grants SET revoked_at=now() WHERE actor_id=(SELECT actor_id FROM participants
              WHERE name='Mentor')""")
    assert "Leo" in ch.read("prepare_delivery", **lease)["text"]
    ch.write("report_delivery", **lease, outcome="confirmed", discord_id="8801")
    [task] = ch.read()["tasks"]
    team.claim(task)
    ch.review()
    assert not team("Leo", "get_governance_brief")["interventions"]
    assert not ch.claim()


def test_idle_checks_spend_nothing_and_group_nearby_messages(team):
    ch = Channel(team, model_calls=10)
    ch.review()
    ch.say("Thanks!", direct=False)
    assert not ch.read("get_moderator_clock")["due"]
    ch.sql("UPDATE discord_connections SET first_waiting=now()-interval '21 seconds'")
    ch.say("All right.", mid="102", direct=False)
    assert ch.read("get_moderator_clock")["due"]
    ch.review()
    assert not ch.claim()
    ch.sql("UPDATE discord_messages SET changed_at=now()-interval '2 days'")
    ch.sql("UPDATE discord_connections SET check_at=now(),review_at=now()")
    ch.review()
    assert not ch.read()["messages"]
    assert not ch.read("get_moderator_clock")["due"]
    assert ch.sql("SELECT model_calls FROM discord_connections")[0]["model_calls"] == 0


def test_project_review_groups_related_work_once_without_merging(team):
    ch = Channel(team)
    common = dict(
        thread_id=ch.thread,
        goal="Trace the source",
        leave_to_requester="Proof",
        acceptance="One citation",
        stop_when="When located",
    )
    for _ in range(2):
        team.write("Mina", "propose_task", **common)
    ch.review()
    assert len(ch.sql("SELECT * FROM moderator_observations")) == 1
    ch.sql("UPDATE discord_connections SET review_at=now()")
    ch.review()
    assert len(ch.sql("SELECT * FROM moderator_observations")) == 1
    assert len(ch.read()["tasks"]) == 2
    assert not ch.claim()


def test_digest_only_includes_tasks_with_actual_changes(team, monkeypatch):
    from board.channels import review

    ch = Channel(team)
    a = team.write(
        "Mina",
        "propose_task",
        thread_id=ch.thread,
        goal="Look up page 42",
        leave_to_requester="Proof",
        acceptance="One citation",
        stop_when="When located",
    )
    team.write(
        "Mina",
        "propose_task",
        thread_id=ch.thread,
        goal="A different chapter",
        leave_to_requester="Proof",
        acceptance="One citation",
        stop_when="When located",
    )
    ch.review()
    monkeypatch.setattr(review, "digest_due", lambda c, d: True)
    ch.review()
    ch.send()
    ch.sql("UPDATE discord_deliveries SET dedup_key='yesterday'")
    team.claim(a)
    ch.review()
    digest = ch.send()["text"]
    assert "page 42" in digest and "different chapter" not in digest
    ch.review()
    assert not ch.claim()


def test_ruling_replies_once_even_without_a_task_and_revisions_correct_the_record(team):
    ch = Channel(team)
    ch.say("Please decide whether the errata apply.")
    ch.review()
    ch.send()
    [question] = ch.read()["questions"]
    ident = question["question_id"]
    assert ch.read()["promises"][0]["watch"] == "ruling"
    team.write(
        "Mentor",
        "decide_question",
        question_id=ident,
        expected_revision=0,
        answer="Use the errata.",
        reason="The note covers this printing.",
    )
    ch.review()
    result = ch.send()
    assert result["reply_to"] == "101" and "Use the errata" in result["text"]
    assert not ch.claim() and not ch.read()["promises"]
    team.write(
        "Mentor",
        "decide_question",
        question_id=ident,
        expected_revision=1,
        answer="Check an earlier note.",
        reason="The table of dates changed.",
    )
    ch.review()
    correction = ch.send()
    assert "earlier ruling" in correction["text"] and "Check an earlier" in correction["text"]
