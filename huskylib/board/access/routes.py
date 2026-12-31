"""The browser uses its own session. MCP and the JSON API always use bearer tokens."""

from pathlib import Path
from uuid import UUID

from fastapi import Request
from pydantic import BaseModel, Field
from starlette.responses import FileResponse, RedirectResponse

from ..core import Credential, Error, invalid
from . import grants, members, oauth
from .uw import CALLBACK, Sessions


class Start(BaseModel):
    destination: str = ""


class Ticket(BaseModel):
    handle: str = Field(pattern="^[A-Za-z0-9_-]{43}$")


def install(app, board):
    sessions = Sessions(board)
    oauth.install(app, board)
    auth = board.auth
    pool = board.pool

    @app.get("/access.js", include_in_schema=False)
    def script():
        return FileResponse(Path(__file__).parent.parent / "site" / "access.js")

    @app.get("/browser/session", include_in_schema=False)
    def status(request: Request):
        active = sessions.current(request, optional=True)
        data = {"demo": auth.portal.demo, "address": auth.resource, "signed_in": active is not None}
        if active:
            with pool.connection() as conn:
                data.update(
                    csrf=active.csrf, account=active.oid, projects=grants.projects(conn, active.oid)
                )
        return data

    @app.post("/browser/login", include_in_schema=False)
    def login(request: Request, args: Start):
        return sessions.begin(request, args.destination)

    @app.get(CALLBACK, include_in_schema=False)
    def callback(request: Request):
        try:
            return sessions.finish(request)
        except Error as exc:
            # Strip authorization codes and any error details from the address bar.
            reason = (
                exc.code
                if exc.code in {"missing_account_type", "not_uw_member"}
                else "sign_in_failed"
            )
            return RedirectResponse(auth.origin + "/#error=" + reason, status_code=303)

    @app.post("/browser/logout", include_in_schema=False)
    def logout(request: Request):
        return sessions.logout(request)

    @app.post("/browser/invite", include_in_schema=False)
    def invitation(request: Request, args: Ticket):
        sessions.current(request)
        with pool.connection() as conn:
            return members.invitation(conn, args.handle)

    @app.post("/browser/join", include_in_schema=False)
    def join(request: Request, args: Ticket):
        account = sessions.current(request)
        with pool.connection() as conn:
            return members.invitation(conn, args.handle, accept_by=account.oid)

    @app.post("/browser/preview", include_in_schema=False)
    def preview(request: Request, args: Ticket):
        session = sessions.current(request)
        with pool.connection() as conn:
            return grants.preview(conn, session, args.handle, auth.resource)

    @app.post("/browser/consent", include_in_schema=False)
    def consent(request: Request, args: grants.Decision):
        session = sessions.current(request)
        with pool.connection() as conn:
            return grants.consent(conn, session, args, auth.resource)

    @app.post("/browser/disconnect/{grant_id}", include_in_schema=False)
    def disconnect(request: Request, grant_id: UUID):
        session = sessions.current(request)
        with pool.connection() as conn:
            return members.disconnect(conn, session.oid, grant_id)

    @app.post("/browser/operations/{name}", include_in_schema=False)
    def operation(request: Request, name: str, args: dict):
        session = sessions.current(request)
        if not isinstance(args.get("project_id"), str):
            raise invalid("Choose a project.")
        credential = Credential(
            browser_digest=session.digest, project_id=args["project_id"], resource=auth.origin
        )
        return board.execute(credential, name, args)
