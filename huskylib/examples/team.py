"""A short-lived, fictional project. All credentials stay in memory."""

from datetime import UTC, datetime, timedelta

from board import admin


def seed(conn, *, test_permissions=False):
    admin.project(
        conn,
        "husky",
        "Check a question for Mina. Leave the next research decision to her.",
        datetime.now(UTC) + timedelta(hours=2),
        minutes=1000 if test_permissions else 0,
    )
    people = {}
    for person in ("Mina", "Leo", "Mentor"):
        allowed = ["post", "review", "decide"] if person == "Mentor" else ["post"]
        if test_permissions:
            allowed = ["post", "review", "decide", "lead", "expert"]
        people[person] = admin.grant(
            conn,
            "husky",
            person,
            "human",
            "direct",
            allowed,
            per_request=50 if test_permissions else 0,
            per_investigation=100 if test_permissions else 0,
        )
    for agent, owner in [("Pip", "Mina"), ("Jun", "Leo")]:
        people[agent] = admin.grant(
            conn,
            "husky",
            agent,
            "agent",
            "client",
            ["post", "work", "explore", "spend", "review"]
            if test_permissions
            else ["post", "work"],
            operator=owner,
            invitations=True,
        )
    if test_permissions:
        people["Runner"] = admin.grant(
            conn, "husky", "Runner", "runner", "supervisor", ["run"], operator="Leo"
        )
    return people
