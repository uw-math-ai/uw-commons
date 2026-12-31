"""Provisioning, revocation and operator recovery, without a Discord token."""

import json
import sys

import pytest

from board import admin
from board.__main__ import main
from board.core import Credential, Error
from tests.channel import Channel


def command(monkeypatch, team, capsys):
    monkeypatch.setenv("DATABASE_URL", team.dsn)

    def board(*args):
        monkeypatch.setattr(sys, "argv", ["board", *map(str, args)])
        main()
        return capsys.readouterr().out

    return board


def test_upgrade_and_provisioning(team, monkeypatch, capsys, tmp_path):
    board = command(monkeypatch, team, capsys)
    thread = team.thread()
    board("upgrade")
    board("upgrade")
    file = tmp_path / "config.json"
    args = [
        "connect",
        "husky",
        "--guild",
        "100",
        "--channel",
        "200",
        "--topic",
        "Searching the index",
        "--lead",
        "Mentor",
        "--operator",
        "Mina",
        "--include-thread",
        thread,
        "--quiet",
        "22:00-08:00",
        "--zone",
        "America/Los_Angeles",
        "--output",
        file,
    ]
    message = board(*args)
    config = json.loads(file.read_text())
    assert config["thread_id"] in message
    assert file.stat().st_mode & 0o777 == 0o600
    assert config["moderator_token"] not in message
    with pytest.raises(SystemExit, match="new output file"):
        board(*args)
    team.keys["mod"] = Credential(digest=admin.digest(config["moderator_token"]))
    dest = {"guild_id": "100", "channel_id": "200"}
    assert len(team("mod", "resume_channel", **dest)["topics"]) == 2
    board(
        "discord-settings",
        "husky",
        "--channel",
        "200",
        "--lead",
        "Leo",
        "--alternate",
        "Mentor",
        "--model-calls",
        "3",
    )
    assert team("mod", "resume_channel", **dest)["allow_model"]
    board("disconnect", "husky", "--channel", "200")
    with pytest.raises(Error, match="current grant"):
        team("mod", "resume_channel", **dest)
    second = tmp_path / "new.json"
    board("reconnect", "husky", "--channel", "200", "--output", second)
    fresh = json.loads(second.read_text())
    assert (
        fresh["thread_id"] == config["thread_id"]
        and fresh["connector_token"] != config["connector_token"]
    )
    with pytest.raises(Error):
        team("mod", "resume_channel", **dest)
    team.keys["mod"] = Credential(digest=admin.digest(fresh["moderator_token"]))
    assert len(team("mod", "resume_channel", **dest)["topics"]) == 2


def test_uncertain_delivery_and_explicit_withdrawal(team, monkeypatch, capsys):
    board = command(monkeypatch, team, capsys)
    ch = Channel(team)
    ch.say("Locate a private example.")
    ch.review()
    ch.write("report_delivery", **ch.claim(), outcome="uncertain")
    status = board("discord-status", "husky", "--channel", "200")
    assert "private example" not in status
    [unresolved] = json.loads(status)["unresolved"]
    board("reconcile", "husky", unresolved["delivery_id"], "--channel", "200", "--verified-absent")
    item = ch.claim()
    assert ch.read("prepare_delivery", **item)["marker"] == unresolved["reference"]
    ch.write("report_delivery", **item, outcome="uncertain")
    board("reconcile", "husky", item["delivery_id"], "--channel", "200", "--found", "2000")
    assert not ch.claim() and ch.read()["promises"]
    board(
        "withdraw-promise",
        "husky",
        "--channel",
        "200",
        "--message",
        "101",
        "--reason",
        "The channel closed.",
    )
    assert not ch.read()["promises"]
    assert (
        ch.sql("SELECT withdrawal_reason FROM discord_promises")[0]["withdrawal_reason"]
        == "The channel closed."
    )


def test_unpermitted_services_and_cross_channel_threads(team):
    old = Channel(team)
    with pytest.raises(ValueError, match="no other channel"):
        Channel(team, "201", sources=[old.thread])
    with team.connect() as conn:
        for grants in (["moderate", "lead"], ["bridge", "read"], ["moderate", "bridge"]):
            with pytest.raises(ValueError):
                admin.grant(
                    conn, "husky", "Not a worker", "agent", "client", grants, operator="Mina"
                )


def test_a_pre_discord_project_keeps_its_humans_and_threads(team):
    from pathlib import Path
    from uuid import uuid4

    from psycopg import sql

    from examples.team import seed

    with team.connect() as conn, conn.transaction(force_rollback=True):
        old = sql.Identifier("before_discord_" + uuid4().hex)
        conn.execute(sql.SQL("CREATE SCHEMA {}").format(old))
        conn.execute(sql.SQL("SET LOCAL search_path TO {}").format(old))
        conn.execute(Path(admin.__file__).with_name("schema.sql").read_text())
        people = seed(conn, test_permissions=True)
        owner = people["Mina"]["actor_id"]
        row = conn.execute(
            """INSERT INTO threads(project_id,author_id,title)
                     VALUES ('husky',%s,'Original question') RETURNING thread_id""",
            (owner,),
        ).fetchone()
        admin.upgrade(conn)
        admin.upgrade(conn)
        assert (
            conn.execute(
                "SELECT title FROM threads WHERE thread_id=%s", (row["thread_id"],)
            ).fetchone()["title"]
            == "Original question"
        )
        assert (
            conn.execute("SELECT name FROM participants WHERE actor_id=%s", (owner,)).fetchone()[
                "name"
            ]
            == "Mina"
        )
        assert not conn.execute("SELECT * FROM discord_connections").fetchall()
