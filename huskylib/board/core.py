"""Run one board operation and all of its effects in one transaction."""

import hashlib
import json
from collections.abc import Callable
from dataclasses import dataclass
from datetime import UTC, datetime
from typing import Annotated, Any
from uuid import UUID, uuid4

from fastapi.encoders import jsonable_encoder
from psycopg import Connection
from psycopg.types.json import Jsonb
from pydantic import (
    AfterValidator,
    AwareDatetime,
    BaseModel,
    ConfigDict,
    StringConstraints,
    ValidationError,
)

Id = UUID
UtcTime = Annotated[AwareDatetime, AfterValidator(lambda value: value.astimezone(UTC))]
Label = Annotated[str, StringConstraints(strip_whitespace=True, min_length=1, max_length=200)]
Text = Annotated[str, StringConstraints(strip_whitespace=True, min_length=1, max_length=12000)]
Key = Annotated[str, StringConstraints(pattern=r"^[a-zA-Z0-9._:-]{1,100}$")]


class Request(BaseModel):
    model_config = ConfigDict(extra="forbid")
    project_id: Key


class Write(Request):
    operation_id: Key


class Error(Exception):
    def __init__(self, code: str, message: str, status: int = 409):
        super().__init__(message)
        self.code = code
        self.status = status

    def reply(self):
        return {"code": self.code, "message": str(self), "retryable": self.status in (429, 503)}


def unavailable():
    return Error("not_available", "This action or item is unavailable to this client.", 404)


def stale():
    return Error("stale_input", "The work changed. Read it again before proceeding.")


def unauthenticated():
    return Error("unauthenticated", "Sign in with a current grant for this project.", 401)


def invalid(message: str):
    return Error("invalid_request", message, 422)


@dataclass(frozen=True)
class Operation:
    model: type[Request]
    permission: str
    run: Callable
    moderator_view: bool = False

    @property
    def description(self):
        return self.run.__doc__


operations: dict[str, Operation] = {}


def operation(model: type[Request], permission: str = "read", *, moderator_view=False):
    def register(fn):
        assert fn.__doc__ and fn.__name__ not in operations
        assert not issubclass(model, Write) or permission != "read"
        assert not moderator_view or (permission == "lead" and not issubclass(model, Write))
        operations[fn.__name__] = Operation(model, permission, fn, moderator_view)
        return fn

    return register


@dataclass(frozen=True)
class Credential:
    """Derived from a browser session or a bearer credential. No caller supplies an actor."""

    digest: bytes | None = None
    issuer: str | None = None
    subject: str | None = None
    client: str | None = None
    expiry: datetime | None = None
    scopes: frozenset[str] | None = None
    browser_digest: bytes | None = None
    project_id: str | None = None
    access_digest: bytes | None = None
    resource: str | None = None


def authenticate(conn: Connection, credential: Credential) -> dict:
    delegated = None
    if credential.browser_digest or credential.access_digest:
        from .access.grants import resolve

        delegated = resolve(conn, credential)
    row = conn.execute(
        """SELECT g.project_id, g.grant_id, g.actor_id, g.permissions, g.per_request,
                  g.per_investigation, g.expires_at, p.kind, p.name, p.operator_id,
                  clock_timestamp() AS now
           FROM grants g JOIN participants p USING (project_id, actor_id)
           WHERE g.revoked_at IS NULL AND g.expires_at > clock_timestamp()
             AND (g.grant_id=%s OR g.token_digest = %s OR (g.issuer = %s AND g.subject = %s AND g.client = %s))""",
        (
            delegated and delegated["grant_id"],
            credential.digest,
            credential.issuer,
            credential.subject,
            credential.client,
        ),
    ).fetchone()
    if not row:
        raise unauthenticated()
    if delegated:
        row["expires_at"] = min(row["expires_at"], delegated["deadline"])
    if credential.expiry:
        row["expires_at"] = min(row["expires_at"], credential.expiry)
    if credential.scopes is not None:
        row["permissions"] = set(row["permissions"]) & credential.scopes
    if row["now"] >= row["expires_at"] or not {"read", "bridge", "moderate"}.intersection(
        row["permissions"]
    ):
        raise unauthenticated()
    return row


@dataclass
class Context:
    conn: Connection
    project: dict
    actor: dict

    @property
    def project_id(self):
        return self.project["project_id"]

    @property
    def actor_id(self):
        return self.actor["actor_id"]

    @property
    def now(self):
        return self.actor["now"]

    def require(self, permission: str):
        if permission not in self.actor["permissions"]:
            raise unavailable()

    def execute(self, sql: str, *params: Any):
        # Every query in an operation takes the authenticated project first.
        return self.conn.execute(sql, (self.project_id, *params))

    def one(self, sql: str, *params: Any):
        row = self.execute(sql, *params).fetchone()
        if not row:
            raise unavailable()
        return row

    def all(self, sql: str, *params: Any):
        return self.execute(sql, *params).fetchall()

    def holds(self):
        return self.all(
            """SELECT hold_id, action, reason, placed_by, placed_at FROM holds
               WHERE project_id=%s AND lifted_at IS NULL ORDER BY placed_at"""
        )

    def active(self, *, renewal=False):
        if not self.project["starts_at"] <= self.now < self.project["ends_at"]:
            raise Error("on_hold", "There is no active plan for this period.")
        if any(h["action"] == "stop" or not renewal for h in self.holds()):
            raise Error("on_hold", "Read the current restrictions before continuing.")

    def event(self, kind: str, subject: UUID, thread: UUID | None = None, *, system=False):
        self.execute(
            """WITH next_event AS (
                   UPDATE projects SET event_number=event_number+1
                   WHERE project_id=%s RETURNING project_id, event_number
               ) INSERT INTO events (project_id, number, kind, actor_id, thread_id, subject_id)
               SELECT project_id, event_number, %s, %s, %s, %s FROM next_event""",
            kind,
            None if system else self.actor_id,
            thread,
            subject,
        )

    def task(self, task_id: UUID):
        return self.one("SELECT * FROM tasks WHERE project_id=%s AND task_id=%s", task_id)

    def set_state(self, task_id: UUID, state: str):
        return self.conn.execute(
            """UPDATE tasks SET state=%s, state_version=state_version+1
               WHERE project_id=%s AND task_id=%s RETURNING *""",
            (state, self.project_id, task_id),
        ).fetchone()


def perform(conn: Connection, credential: Credential, name: str, data: dict) -> dict:
    """The project lock orders claims, period changes, receipts and event numbers."""
    from .work import expire_claims

    with conn.transaction():
        # Apply UTC to query results and timestamps inside PostgreSQL JSON aggregates.
        conn.execute("SET LOCAL TIME ZONE 'UTC'")
        actor = authenticate(conn, credential)
        op = operations.get(name)
        if not op:
            raise Error("unsupported_operation", "Check the tools offered by this server.", 404)
        permission = (
            "moderate"
            if op.moderator_view and "moderate" in actor["permissions"]
            else op.permission
        )
        if permission not in actor["permissions"]:
            raise unavailable()
        try:
            args = op.model.model_validate(data)
        except ValidationError as exc:
            first = exc.errors(include_input=False, include_context=False, include_url=False)[0]
            field = ".".join(map(str, first["loc"]))
            raise invalid(f"Check {field or 'arguments'}. {first['msg']}") from None
        if args.project_id != actor["project_id"]:
            raise unavailable()

        project = conn.execute(
            "SELECT * FROM projects WHERE project_id=%s FOR UPDATE", (args.project_id,)
        ).fetchone()
        # A grant or deadline may have changed while this request waited.
        ctx = Context(conn, project, authenticate(conn, credential))
        ctx.require(permission)
        if isinstance(args, Write):
            values = args.model_dump(mode="json")
            # A receipt must not become a second archive of a Discord conversation.
            # Service writes return identifiers and states. Read excerpts under the live grant.
            if op.permission in ("bridge", "moderate"):
                encoded = json.dumps(values, sort_keys=True, separators=(",", ":")).encode()
                values = {"sha256": hashlib.sha256(encoded).hexdigest()}
            receipt = ctx.execute(
                """SELECT operation, arguments, reply FROM receipts
                   WHERE project_id=%s AND actor_id=%s AND operation_id=%s""",
                ctx.actor_id,
                args.operation_id,
            ).fetchone()
            if receipt:
                if receipt["operation"] != name or receipt["arguments"] != values:
                    raise Error("operation_conflict", "This identifier already has another use.")
                return receipt["reply"]

        expire_claims(ctx)
        reply = jsonable_encoder(op.run(ctx, args))
        if isinstance(args, Write):
            reply["receipt_id"] = str(uuid4())
            ctx.execute(
                """INSERT INTO receipts
                   (project_id, actor_id, operation_id, receipt_id, operation, arguments, reply)
                   VALUES (%s,%s,%s,%s,%s,%s,%s)""",
                ctx.actor_id,
                args.operation_id,
                reply["receipt_id"],
                name,
                Jsonb(values),
                Jsonb(reply),
            )
        return reply
