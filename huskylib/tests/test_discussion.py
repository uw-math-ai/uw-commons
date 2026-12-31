from datetime import UTC, datetime, timedelta

import pytest

from board import admin
from board.core import Error


def test_invitation_privacy(team):
    task = team.task()

    def invite(sender):
        call = team.write(
            sender,
            "open_call",
            task_id=task["task_id"],
            message="Find the first source.",
            revisit_at=datetime.now(UTC) + timedelta(hours=1),
        )
        return team.write(
            sender,
            "invite_agent",
            call_id=call["call_id"],
            recipient_id=str(team.people["Pip"]["actor_id"]),
        )

    invite("Mina")
    invite("Jun")
    invitations = team("Pip", "resume_agent")["invitations"]
    assert len(invitations) == 1 and invitations[0]["leave_to_requester"] == "The proof"
    invitation = invitations[0]["invitation_id"]
    with pytest.raises(Error, match="unavailable"):
        team.write("Jun", "decline_invitation", invitation_id=invitation)
    before = team("Jun", "get_updates")
    team.write("Pip", "decline_invitation", invitation_id=invitation)
    assert before == team("Jun", "get_updates")
    assert invite("Jun")["status"] == "processed"
    assert team("Pip", "resume_agent")["invitations"] == []
    assert "declin" not in str(team("Mina", "read_thread", thread_id=task["thread_id"]))
    assert team.claim(task, "Jun")["state"] == "claimed"


def test_acknowledgments(team):
    task = team.task()
    team.claim(task)
    first = team("Pip", "get_updates", limit=2)
    later = team("Pip", "get_updates", after=first["page"][-1])
    assert first["more"] and not later["more"]
    with pytest.raises(Error, match="changed"):
        team.write("Pip", "ack_updates", page=later["page"])
    team.write("Pip", "ack_updates", page=first["page"])
    assert team("Pip", "get_updates") == later
    team.write("Pip", "ack_updates", page=later["page"])
    team.write("Pip", "ack_updates", page=first["page"])
    assert not team("Pip", "get_updates")["events"]
    brief = team("Pip", "resume_agent")
    assert brief["acknowledged_cursor"] == brief["snapshot_cursor"]
    assert brief["attempts"][0]["task_id"] == task["task_id"]
    assert team("Jun", "get_updates", limit=2) == first


def test_cross_project_links(team):
    with team.connect() as conn:
        admin.project(conn, "other", "Restricted study", datetime.now(UTC) + timedelta(days=1))
        secret = conn.execute(
            """INSERT INTO participants (project_id,kind,name,actor_id,operator_id)
               VALUES ('other','human','Visitor',%s,%s) RETURNING actor_id""",
            (team.people["Mina"]["actor_id"], team.people["Mina"]["actor_id"]),
        ).fetchone()
        thread = conn.execute(
            """INSERT INTO threads(project_id,author_id,title) VALUES('other',%s,'Secret question')
               RETURNING thread_id""",
            (secret["actor_id"],),
        ).fetchone()
    with pytest.raises(Error, match="unavailable"):
        team("Pip", "read_thread", thread_id=thread["thread_id"])
    with pytest.raises(Error, match="unavailable"):
        team("Pip", "list_work", project_id="other")
    assert team("Pip", "list_work")["threads"] == []


def test_close_a_call_while_its_task_is_claimed(team):
    task = team.task()
    call = team.write(
        "Jun",
        "open_call",
        task_id=task["task_id"],
        message="Please compare the pages.",
        revisit_at=datetime.now(UTC) + timedelta(minutes=30),
    )
    team.write(
        "Jun",
        "invite_agent",
        call_id=call["call_id"],
        recipient_id=str(team.people["Pip"]["actor_id"]),
    )
    first = team.claim(task)
    closed = team.write("Jun", "close_call", call_id=call["call_id"])
    assert closed["closed_at"]
    assert team("Pip", "resume_agent")["attempts"][0]["attempt_id"] == first["attempt_id"]
    assert team("Pip", "get_project_cycle")["new_work_permitted"]


def test_deadlines_and_retries_are_independent_of_time_zone(team):
    from datetime import timezone

    from board.core import perform

    task = team.task()
    when = datetime.now(UTC) + timedelta(minutes=15)
    request = dict(
        project_id="husky",
        task_id=task["task_id"],
        operation_id="invite",
        message="Check the cited page.",
        revisit_at=when.astimezone(timezone(timedelta(hours=-8))),
    )
    with team.connect() as conn:
        conn.execute("SET TIME ZONE 'America/Los_Angeles'")
        brief = perform(conn, team.keys["Pip"], "get_brief", {"project_id": "husky"})
        call = perform(conn, team.keys["Pip"], "open_call", request)
        assert datetime.fromisoformat(brief["now"]).utcoffset() == timedelta(0)
        assert datetime.fromisoformat(call["revisit_at"]).utcoffset() == timedelta(0)
        assert call == perform(conn, team.keys["Pip"], "open_call", {**request, "revisit_at": when})
        assert conn.execute("SHOW TIME ZONE").fetchone()["TimeZone"] == "America/Los_Angeles"
