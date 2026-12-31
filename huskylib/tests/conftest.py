"""Every test gets a new PostgreSQL schema, including the production constraints."""

from uuid import uuid4

import psycopg
import pytest
from jsonschema import Draft202012Validator
from psycopg.rows import dict_row

from board import admin
from board.core import Credential, operations, perform
from board.results import result_schema
from board.web import create_app  # noqa: F401
from examples.database import database, schema
from examples.team import seed


@pytest.fixture(scope="session")
def test_database():
    with database() as url:
        yield url


@pytest.fixture
def dsn(test_database):
    with schema(test_database) as url:
        yield url


class Team:
    def __init__(self, dsn):
        self.dsn = dsn
        with self.connect() as conn:
            self.people = seed(conn, test_permissions=True)
        self.keys = {n: Credential(digest=admin.digest(r["token"])) for n, r in self.people.items()}

    def connect(self):
        return psycopg.connect(self.dsn, row_factory=dict_row, autocommit=True)

    def __call__(self, who, operation, **kwargs):
        with self.connect() as conn:
            reply = perform(conn, self.keys[who], operation, {"project_id": "husky", **kwargs})
            Draft202012Validator(result_schema(operation, operations[operation])).validate(reply)
            return reply

    def write(self, who, op, **kw):
        kw.setdefault("operation_id", uuid4().hex)
        return self(who, op, **kw)

    def session(self, worker):
        return self.write(worker, "open_session", label=worker)["session_id"]

    def thread(self):
        return self.write(
            "Mina",
            "open_thread",
            title="A source comparison",
            body="Find the pages. I will decide how to revise the argument.",
        )["thread_id"]

    def task(self, **args):
        return self.write(
            "Mina",
            "propose_task",
            thread_id=self.thread(),
            goal="Find both passages",
            leave_to_requester="The proof",
            acceptance="Give the pages and the comparison.",
            stop_when="Both pages located.",
            **args,
        )

    def claim(self, task, worker="Pip", **kwargs):
        return self.write(
            worker,
            "claim_task",
            task_id=task["task_id"],
            state_version=task["state_version"],
            terms_revision=task["terms_revision"],
            session_id=kwargs.pop("session_id", None) or self.session(worker),
            plan="Check the edition",
            funding=kwargs.pop("funding", {"source": "operator"}),
            **kwargs,
        )


@pytest.fixture
def team(dsn):
    return Team(dsn)


@pytest.fixture
def portal(team, monkeypatch):
    from .portal import Portal

    return Portal(team, monkeypatch)
