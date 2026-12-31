"""Two independent ways to reach a board. Clients keep their own credentials."""

import json
from urllib.error import HTTPError
from urllib.request import HTTPRedirectHandler, ProxyHandler, Request, build_opener
from uuid import uuid4

import httpx2
from mcp import Client


class Bearer(httpx2.Auth):
    def __init__(self, token):
        self.token = token

    def auth_flow(self, request):
        request.headers["Authorization"] = "Bearer " + self.token
        yield request


def agent(url, token):
    return Client(url + "/mcp", auth=Bearer(token), read_timeout_seconds=10)


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        return None


class Direct:
    """Send JSON without using the MCP SDK or importing any board implementation."""

    def __init__(self, url, token, project_id="husky"):
        self.url = url
        self.token = token
        self.project_id = project_id

    def call(self, name, **data):
        request = Request(
            self.url + "/v1/operations/" + name,
            data=json.dumps({"project_id": self.project_id, **data}).encode(),
            headers={"Authorization": "Bearer " + self.token, "Content-Type": "application/json"},
        )
        try:
            response = build_opener(ProxyHandler({}), NoRedirect()).open(request, timeout=10)
        except HTTPError as exc:
            response = exc
        with response:
            return response.status, json.load(response)

    def read(self, name, **data):
        status, reply = self.call(name, **data)
        if status != 200:
            raise RuntimeError(reply)
        return reply

    def write(self, name, **data):
        data.setdefault("operation_id", uuid4().hex)
        return self.read(name, **data)


def control(attempt):
    return {k: attempt[k] for k in ("session_id", "attempt_id", "control_revision")}


def terms(task):
    return {k: task[k] for k in ("task_id", "terms_revision", "state_version")}
