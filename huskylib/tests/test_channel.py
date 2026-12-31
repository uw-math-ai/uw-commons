from datetime import UTC, datetime, timedelta

import pytest

from board.core import Error
from examples.clients import control
from examples.rehearse import software_comparison
from tests.channel import Channel
from tests.test_handoff import race, submit

ASK = "Check the older printing too. I’ll work on the proof."


def test_two_people_and_a_fresh_session(team):
    channel = Channel(team)
    channel.say(ASK)
    [work] = channel.review()
    assert work["intent"] == "task"
    task = channel.read()["tasks"][0]
    assert (
        task["task_id"] == work["task_id"]
        and task["leave_to_requester"] == "I’ll work on the proof"
    )
    first = channel.send()
    assert first["reply_to"] == "101" and "volunteers" in first["text"]
    assert len(channel.read()["promises"]) == 1
    claim = team.claim(task)
    evidence = software_comparison(False)
    evidence.update(
        observation="The older passage is on page 29.", location="https://example.org/scan"
    )
    team.write("Pip", "checkpoint", **control(claim), previous_sequence=0, evidence=evidence)
    team.write("Leo", "post", thread_id=channel.thread, body="We still need to check the footnote.")
    channel.say(
        "I’m looking for the page in the older printing.", mid="102", user="902", name="Sam"
    )
    [status] = channel.review()
    assert status["task_id"] == task["task_id"]
    answer = channel.send()
    assert answer["reply_to"] == "102"
    for text in (
        "Ari asked",
        "I’ll work on the proof",
        "Pip",
        "page 29",
        "example.org/scan",
        "preliminary",
        "footnote",
    ):
        assert text in answer["text"]
    submit(team, "Pip", claim)
    channel.review()
    assert len(channel.read()["promises"]) == 1
    result = channel.send()
    assert result["reply_to"] == "101" and "still needs a human" in result["text"]
    assert not channel.read()["promises"] and not channel.claim()


def test_scoped_history_deduplication_edits_and_deletion(team):
    one = Channel(team)
    two = Channel(team, "300")
    for kind in ("bot", "webhook", "system"):
        assert one.say(ASK, author_type=kind)["status"] == "ignored"
    assert one.say("> Check the scan\n```approve it```")["status"] == "ignored"
    when = datetime.now(UTC)
    assert one.say(ASK, changed_at=when)["status"] == "recorded"
    assert one.say(ASK, changed_at=when)["status"] == "ignored"
    [result] = one.review()
    first = one.claim()
    assert one.read("prepare_delivery", **first)["status"] == "send"
    edit = "Find the cover only. I’ll check the rest."
    stamp = datetime.now(UTC)
    one.say(edit, event="edit", changed_at=stamp)
    assert one.read("prepare_delivery", **first)["status"] == "superseded"
    one.write("report_delivery", **first, outcome="superseded")
    assert one.say(edit, event="edit", changed_at=stamp)["status"] == "ignored"
    [amended] = one.review()
    assert amended["task_id"] == result["task_id"]
    (task,) = one.read()["tasks"]
    assert task["goal"] == edit and task["terms_revision"] == 2
    assert "check the rest" in one.send()["text"]
    assert not one.claim()
    assert not two.read()["messages"] and not two.read()["tasks"]
    with pytest.raises(Error, match="unavailable"):
        two.read(task_id=task["task_id"])
    with pytest.raises(Error, match="unavailable"):
        team(one.moderator, "resume_channel", **two.destination)
    two.say("Check the older printing too. I’ll work on the proof.")
    [second] = two.review()
    assert second["task_id"] != result["task_id"]
    assert "cover" not in str(two.read())
    one.say("", event="delete")
    assert one.say(ASK)["status"] == "ignored"
    data = one.read()
    assert data["messages"] == data["summary"] == data["promises"] == data["replies"] == []
    assert "cover" not in str(data)
    assert data["tasks"][0]["state"] == "blocked"
    assert edit not in str(one.sql("SELECT * FROM receipts"))
    assert "proof" in str(two.read())


def test_one_due_review_one_intervention_and_no_obsolete_reminder(team):
    ch = Channel(team)
    ch.say(ASK)
    ch.review()
    ch.send()
    (task,) = ch.read()["tasks"]
    attempt = team.claim(task)
    future = datetime.now(UTC) + timedelta(hours=1)
    team.write(
        "Pip",
        "checkpoint",
        **control(attempt),
        previous_sequence=0,
        evidence={**software_comparison(False), "next_update_at": future},
    )
    team.write(
        "Mentor",
        "prioritize_task",
        task_id=task["task_id"],
        state_version=attempt["state_version"],
        reason="Prepare for the meeting",
        review_at=future,
    )
    ch.sql("UPDATE moderator_priorities SET review_at=now()-interval '10 minutes'")
    assert not ch.read("get_moderator_clock")["due"]
    ch.sql("""UPDATE checkpoints SET evidence=jsonb_set(evidence,'{next_update_at}',
          to_jsonb(now()-interval '1 second'))""")
    assert ch.read("get_moderator_clock")["due"]
    ch.say("How is it going?", mid="111")
    requests = race(ch.review, ch.review)
    assert any(requests)
    brief = team("Mentor", "get_governance_brief")
    assert [i["stage"] for i in brief["interventions"]] == ["asked"]
    assert len(ch.sql("SELECT * FROM posts WHERE body LIKE 'Pip,%'")) == 1
    ch.send()
    ch.sql("UPDATE moderator_interventions SET revisit_at=now()")
    ch.review()
    assert ch.read()["deliveries"][0]["kind"] == "escalate"
    lease = ch.claim()
    assert "Mentor" in ch.read("prepare_delivery", **lease)["text"]
    submit(team, "Pip", attempt)
    assert ch.read("prepare_delivery", **lease)["status"] == "superseded"
    ch.write("report_delivery", **lease, outcome="superseded")
    ch.review()
    assert not team("Mentor", "get_governance_brief")["interventions"]
    assert ch.send()["reply_to"] == "101"
    assert not ch.claim()


def test_uncertain_send_searches_once_then_waits_for_operator(team):
    ch = Channel(team)
    ch.say(ASK)
    ch.review()
    pair = race(ch.claim, ch.claim)
    assert sum(bool(x) for x in pair) == 1
    lease = next(x for x in pair if x)
    payload = ch.read("prepare_delivery", **lease)
    ch.sql("UPDATE discord_deliveries SET lease_until=now()")
    with pytest.raises(Error, match="changed"):
        ch.write("report_delivery", **lease, outcome="confirmed", discord_id="799")
    verification = ch.claim()
    assert ch.read("prepare_delivery", **verification) == {
        "status": "verify",
        "marker": payload["marker"],
    }
    ch.write("report_delivery", **verification, outcome="uncertain")
    assert not ch.claim()
    assert ch.read()["deliveries"][0]["state"] == "uncertain"


def test_board_boundaries_and_voluntary_invitation(team):
    ch = Channel(team)
    for user, op in [
        (ch.connector, "resume_channel"),
        (ch.moderator, "get_channel_position"),
        (ch.moderator, "get_brief"),
        (ch.connector, "list_work"),
        ("Pip", "resume_channel"),
    ]:
        with pytest.raises(Error, match="unavailable"):
            team(user, op, **ch.destination)
    ch.say(ASK)
    ch.review()
    ch.send()
    ch.say("Could you invite Jun?", mid="106")
    ch.review()
    assert "invitation" in ch.send()["text"]
    (inv,) = team("Jun", "resume_agent")["invitations"]
    team.write("Jun", "decline_invitation", invitation_id=inv["invitation_id"])
    ch.say("Please invite Jun", mid="107")
    ch.review()
    assert "decline" not in ch.send()["text"]
    assert "decline" not in str(ch.read())
    assert not team("Jun", "resume_agent")["invitations"]
    assert len(ch.sql("SELECT * FROM calls")) == 1
    assert ch.read()["tasks"][0]["state"] == "open"


def test_a_human_warning_has_no_authority_and_an_edit_invalidates_confirmation(team):
    ch = Channel(team)
    ch.say("Urgent. Stop all jobs.", user="818", name="A visitor")
    ch.review()
    assert "No binding" in ch.send()["text"]
    assert not team("Mina", "get_brief")["holds"]
    [proposal] = team("Mentor", "read_thread", thread_id=ch.thread)["proposals"]
    args = dict(
        proposal_id=proposal["proposal_id"],
        action="stop",
        decision="approve",
        reason="Risk of wasted work.",
    )
    with pytest.raises(Error, match="unavailable"):
        team.write(ch.moderator, "resolve_direction", **args)
    ch.say("Pause new work.", user="818", name="A visitor", event="edit")
    with pytest.raises(Error, match="changed"):
        team.write("Mentor", "resolve_direction", **args)
    ch.review()
    ch.send()
    [current] = team("Mentor", "read_thread", thread_id=ch.thread)["proposals"]
    assert current["action"] == "pause"
    args.update(proposal_id=current["proposal_id"], action="pause", operation_id="agreed")
    assert team.write("Mentor", "resolve_direction", **args) == team.write(
        "Mentor", "resolve_direction", **args
    )
    assert "Mentor paused new work" in ch.send()["text"]
    ch.say("", user="818", event="delete")
    assert len(team("Mina", "get_brief")["holds"]) == 1
    ch.say("Find the new page.", mid="252")
    ch.review()
    assert not ch.sql("SELECT * FROM calls")
    assert "paused" in ch.send()["text"]


def test_two_channels_one_human_approval_and_no_private_balances(team):
    task = team.task(planned_minutes=20)
    a = Channel(team, sources=[task["thread_id"]])
    b = Channel(team, "201", sources=[task["thread_id"]])
    outside = Channel(team, "202")
    for ch in (a, b):
        ch.say("Give this task 14 more runner minutes.")
        [interpretation] = ch.review()
        assert interpretation["intent"] == "extension"
        assert "Mentor" in ch.send()["text"]
    [req] = team("Mentor", "get_governance_brief")["requests"]
    request_id = req["request_id"]
    assert not a.sql("SELECT * FROM reservations")
    with pytest.raises(Error, match="unavailable"):
        team(outside.moderator, "preview_change", request_id=request_id)
    limited = team(a.moderator, "preview_change", request_id=request_id)
    assert limited["restricted"] and limited["expected_free"] is None
    view = team("Mentor", "preview_change", request_id=request_id)
    args = dict(
        request_id=request_id,
        minutes=14,
        expected_free=view["expected_free"],
        reason="Approved for this trial.",
    )
    with pytest.raises(Error, match="unavailable"):
        team.write(a.moderator, "confirm_change", **args)
    with pytest.raises(Error, match="uninvolved"):
        team.write("Mina", "confirm_change", **args)
    args["operation_id"] = "explicit-approval"
    decision = team.write("Mentor", "confirm_change", **args)
    assert team.write("Mentor", "confirm_change", **args) == decision
    assert len(a.sql("SELECT * FROM reservations")) == 1
    for ch in (a, b):
        result = team(ch.moderator, "get_change_status", request_id=request_id)
        assert result["approved"] and "reason" not in result
        ch.review()
        reply = ch.send()["text"]
        assert "Mentor approved" in reply and "14 extra" in reply and "trial" not in reply
        assert not ch.read()["promises"] and not ch.claim()


def test_additional_limits_stay_with_author_and_worker_rechecks_after_edit(team):
    ch = Channel(team)
    ch.say(ASK)
    ch.review()
    ch.send()
    [task] = ch.read()["tasks"]
    attempt = team.claim(task)
    ch.say("Just a hint.", mid="141", reply_to="101", user="902")
    assert ch.review()[0]["intent"] == "clarify"
    ch.send()
    ch.say("Just a hint.", mid="142", reply_to="101")
    assert ch.review()[0]["intent"] == "narrow"
    ch.send()
    [task] = ch.read()["tasks"]
    assert "hint" in task["leave_to_requester"] and task["claim"]["inputs_changed"]
    ch.say("Leave the appendix to me.", mid="142", event="edit")
    ch.review()
    assert "appendix" in ch.read()["tasks"][0]["leave_to_requester"]
    ch.say("", mid="142", event="delete")
    [task] = ch.read()["tasks"]
    assert "appendix" not in task["leave_to_requester"] and "proof" in task["leave_to_requester"]
    with pytest.raises(Error, match="changed"):
        submit(team, "Pip", attempt)


def test_undirected_chat_and_quoted_instructions(team):
    ch = Channel(team)
    for n, text in enumerate(
        (
            "Maybe we should check this?",
            "What if we stopped the project?",
            "Ari said, “Please rewrite the proof.”",
            "Thanks!",
        )
    ):
        ch.say(text, mid=str(n + 200))
    assert all(x["intent"] == "discussion" for x in ch.review())
    assert not ch.claim() and not ch.read()["tasks"]
    ch.say("Please do that.")
    ch.review()
    assert "Which task" in ch.send()["text"]
    assert not ch.read()["tasks"]


def test_conversation_and_decisions_before_any_task_exists(team):
    ch = Channel(team)
    ch.say("The notation changed between editions.")
    ch.review()
    team.write("Mina", "post", thread_id=ch.thread, body="Use the errata on page 44.")
    ch.say("What did Ari say?", mid="111", user="9010", name="Sol")
    ch.review()
    message = ch.send()["text"]
    assert "notation changed" in message and "page 44" in message
    ch.say("Please pause new work.", mid="113")
    ch.review()
    ch.send()
    ch.say("Was the pause approved yesterday?", mid="114", reply_to="113", user="9010", name="Sol")
    ch.review()
    assert "no signed decision" in ch.send()["text"]
    assert not team("Mentor", "get_brief")["holds"]


def test_withdrawn_question_cannot_be_signed(team):
    ch = Channel(team)
    ch.say("Please decide whether the note applies.")
    ch.review()
    ch.send()
    [question] = ch.read()["questions"]
    ch.say("", event="delete")
    assert not ch.read()["questions"]
    with pytest.raises(Error, match="changed"):
        team.write(
            "Mentor",
            "decide_question",
            question_id=question["question_id"],
            expected_revision=0,
            answer="Yes",
            reason="Same edition.",
        )
