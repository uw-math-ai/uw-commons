"""Check actual CLI sign-in without a model account. Use disposable profiles only."""

import os
import pty
import re
import select
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from urllib.parse import urlsplit

import httpx

from examples.signin import KEY, rehearsal

LABEL = "husky-demo"


def authorize(browser, url, link, name):
    """Respond as the simulated member. No authority or token leaves loopback."""
    result = browser.get(link)
    assert result.status_code == 302
    target = result.headers["location"]
    assert target.startswith(url + "/#connect=")
    request = urlsplit(target).fragment.split("=")[1]
    preview = browser.post("/browser/preview", json={"handle": request})
    preview.raise_for_status()
    callback = preview.json()["callback"]
    assert urlsplit(callback).hostname in {"localhost", "127.0.0.1"}
    consent = browser.post(
        "/browser/consent",
        json={"request": request, "approve": True, "project_id": KEY, "name": name},
    )
    consent.raise_for_status()
    reply = consent.json()["url"]
    assert reply.startswith(callback + "?")
    return reply


def login(command, browser, url, app):
    # Both clients hide callback input, so run the real --no-browser prompt in a PTY.
    # Never copy terminal contents (which include OAuth state) into build logs.
    master, slave = pty.openpty()
    program = subprocess.Popen(
        [*command["args"], "login", LABEL, "--no-browser"],
        env=command["env"],
        cwd=command["cwd"],
        stdin=slave,
        stdout=slave,
        stderr=slave,
    )
    try:
        deadline = time.monotonic() + 45
        output = b""
        approved = False
        pattern = re.compile(
            re.escape(url.encode()) + rb"/authorize\?[^\s\x07\x1b]+(?=[\s\x07\x1b])"
        )
        while program.poll() is None and time.monotonic() < deadline:
            if select.select([master], [], [], 0.25)[0]:
                chunk = os.read(master, 8192)
                if not approved:
                    output += chunk
                    if match := pattern.search(output):
                        reply = authorize(browser, url, match[0].decode(), app)
                        os.write(master, reply.encode() + b"\r")
                        approved = True
        if not approved or program.poll() != 0:
            raise RuntimeError(f"{app} did not finish its browser login.")
    finally:
        if program.poll() is None:
            program.kill()
        program.wait()
        os.close(slave)
        os.close(master)


def check(browser, url, app):
    with tempfile.TemporaryDirectory() as directory:
        options = dict(
            cwd=directory,
            env={
                "HOME": directory,
                "PATH": os.environ["PATH"],
                "LANG": "en_US.UTF-8",
                "NO_COLOR": "1",
                "TERM": "dumb",
                "CODEX_HOME": directory,
                "CLAUDE_CONFIG_DIR": str(Path(directory) / "conf"),
                "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC": "1",
            },
        )

        def run(*args):
            return subprocess.run(
                [app, "mcp", *args], **options, timeout=45, check=True, capture_output=True
            ).stdout

        if app == "codex":
            # Avoid opening a real browser during add. Start the documented login directly.
            (Path(directory) / "config.toml").write_text(
                f'mcp_oauth_credentials_store = "file"\n[mcp_servers.{LABEL}]\nurl = "{url}/mcp"\n'
            )
        else:
            run(
                "add",
                "--transport",
                "http",
                "--client-id",
                "husky-claude-code",
                LABEL,
                url + "/mcp",
            )
        login({"args": [app, "mcp"], **options}, browser, url, app)
        try:
            # This is a separate process. Claude probes /mcp. Codex reports its stored login.
            status = run("list")
            assert LABEL.encode() in status
            profile = browser.get("/browser/session").json()["projects"][0]
            record = next(c for c in profile["connections"] if c["name"] == app)
            assert record["connected_at"]
            if app == "claude":
                assert record["first_used_at"], "Claude Code did not reuse the approved credential."
            else:
                assert b"OAuth" in status, "Codex did not retain the login."
            print(f"{app} signed in and reused its login in a fresh process.")
        finally:
            run("logout", LABEL)


if __name__ == "__main__":
    with (
        rehearsal() as (url, _),
        httpx.Client(base_url=url, trust_env=False, headers={"Origin": url}) as browser,
    ):
        start = browser.post("/browser/login", json={}).json()
        assert start["url"].startswith("/auth/uw/callback?")
        assert browser.get(start["url"]).status_code == 303
        browser.headers["X-Husky-CSRF"] = browser.get("/browser/session").json()["csrf"]
        for app in sys.argv[1:] or ["codex", "claude"]:
            assert app in {"codex", "claude"}
            check(browser, url, app)
