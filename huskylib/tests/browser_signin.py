"""Exercise sign-in, both approvals and disconnection with a clean browser profile."""

import asyncio
import os
from concurrent.futures import ThreadPoolExecutor
from datetime import UTC, datetime, timedelta
from uuid import uuid4

import httpx
import psycopg
from playwright.sync_api import expect, sync_playwright
from psycopg.rows import dict_row

from board import admin
from board.access import members, uw
from examples.clients import agent
from examples.localhost import server
from examples.signin import KEY, SOURCE, TITLE, rehearsal

from .browser import snapshot
from .portal import params
from .test_connections import CLAUDE_CODE, CODEX, Connection


async def read(url, token):
    async with agent(url, token) as client:
        reply = await client.call_tool("resume_agent", {"project_id": KEY})
        assert not reply.is_error
        assert reply.structured_content["name"] == "Finch"
        assert reply.structured_content["permissions"] == ["read"]


def fits(page):
    for width in (320, 390, 1280):
        page.set_viewport_size({"width": width, "height": 885})
        assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth")
        assert page.evaluate(
            "[...document.querySelectorAll('dialog[open]')].every(d=>d.scrollWidth<=d.clientWidth)"
        )


def check_invite(browser, url, dsn):
    with psycopg.connect(dsn, row_factory=dict_row) as conn:
        admin.project(
            conn,
            "another",
            "A new project",
            datetime.now(UTC) + timedelta(days=1),
            title="Second project",
        )
        invitation = members.invite(conn, "another", "Mina", ["codex"], [])
    context = browser.new_context()
    context.set_default_timeout(5000)
    page = context.new_page()
    link = url + "/#join=" + invitation["token"]
    page.goto(link)
    page.get_by_text("Continue as Mina Chen").click()
    expect(page.get_by_role("heading", name="Second project")).to_be_visible()
    assert invitation["token"] not in page.url
    page.get_by_role("button", name="Join project").click()
    expect(page.locator("#plan h2")).to_have_text("Second project")
    page.get_by_role("button", name="Connect an agent").click()
    expect(page.get_by_text("Claude Code", exact=True)).to_have_count(0)
    page.get_by_role("button", name="Close").click()
    page.get_by_role("button", name="My projects").click()
    page.get_by_role("button", name=TITLE).click()
    expect(page.locator("#plan h2")).to_have_text(TITLE)
    with httpx.Client(base_url=url, trust_env=False) as app:
        flow = Connection(app, origin=url)
        page.goto(flow.location)
        select = page.get_by_role("combobox", name="Project")
        expect(select).to_have_value("")
        expect(page.get_by_role("button", name="Allow reading")).to_have_count(0)
        select.select_option(value="another")
        expect(page.get_by_role("button", name="Allow reading")).to_be_visible()
        expect(page.get_by_text("Allow more than reading")).to_have_count(0)
        select.select_option(value=KEY)
        expect(page.get_by_text("Allow more than reading")).to_be_visible()
    page.goto(link)
    expect(page.locator("#notice")).to_contain_text("already used")
    context.close()


def inspect(browser, url):
    errors = []
    context = browser.new_context(viewport={"width": 1280, "height": 885})
    context.set_default_timeout(4500)
    context.on("weberror", lambda error: errors.append(error.error))
    page = context.new_page()
    page.goto(url)
    expect(page.get_by_role("heading", name=TITLE)).to_be_visible()
    snapshot(page, "stacks-home")
    fits(page)
    page.get_by_text("Continue as Mina Chen").click()
    expect(
        page.get_by_role("link", name="AlgebraicSpacesAndStacks.lean", exact=False)
    ).to_have_attribute("href", SOURCE)
    expect(page.locator("#notice")).to_be_hidden()
    snapshot(page, "stacks")
    fits(page)
    page.set_viewport_size({"width": 390, "height": 800})
    snapshot(page, "stacks-mobile")
    page.get_by_role("button", name="Connect an agent").click()
    expect(page.get_by_text("Claude on the web")).to_have_count(0)
    fits(page)
    snapshot(page, "stacks-choose")
    page.get_by_text("Codex with ChatGPT").click()
    expect(page.locator("#connect code").first).to_have_text(url + "/mcp")
    snapshot(page, "stacks-codex")
    page.get_by_text("Use the Codex command line").click()
    expect(page.locator("#connect code").nth(1)).to_have_text(
        "codex mcp add husky-demo --url " + url + "/mcp"
    )
    fits(page)
    with httpx.Client(base_url=url, trust_env=False) as app:
        flow = Connection(app, origin=url)
        approval = context.new_page()
        callbacks = []

        def callback(route):
            callbacks.append(params(route.request.url))
            route.fulfill(status=200, body="Back in client.")

        approval.route(CODEX + "?*", callback)
        approval.goto(flow.location)
        expect(approval.get_by_role("heading", name=TITLE)).to_be_visible()
        approval.get_by_label("Name your agent").fill("Finch")
        approval.get_by_text("Allow more than reading").click()
        approval.get_by_label("Post messages and propose tasks").check()
        expect(approval.get_by_role("button", name="Allow selected actions")).to_be_visible()
        approval.get_by_label("Post messages and propose tasks").uncheck()
        approval.get_by_text("Allow more than reading").click()
        fits(approval)
        snapshot(approval, "stacks-allow")
        approval.get_by_role("button", name="Allow reading").click()
        approval.get_by_text("Back in client.").wait_for()
        assert callbacks[0]["state"] == flow.args["state"]
        reply = app.post(
            "/token",
            data={
                "client_id": flow.client_id,
                "grant_type": "authorization_code",
                "code": callbacks[0]["code"],
                "code_verifier": flow.verifier,
                "redirect_uri": CODEX,
                "resource": url + "/mcp",
            },
        )
        reply.raise_for_status()
        tokens = reply.json()
        expect(page.locator("#options [role=status]")).to_contain_text("Approved.", timeout=8000)
        with ThreadPoolExecutor(max_workers=1) as pool:
            pool.submit(asyncio.run, read(url, tokens["access_token"])).result(timeout=14)
        expect(page.locator("#options [role=status]")).to_have_text(
            "Finch is connected to Codex.", timeout=8000
        )
        page.get_by_role("button", name="Close").click()
        snapshot(page, "stacks-agent")
        page.get_by_role("button", name="Connect an agent").click()
        page.get_by_text("Claude Code", exact=True).click()
        expect(page.locator("#connect code")).to_contain_text("--client-id husky-claude-code")
        fits(page)
        page.get_by_role("button", name="Close").click()
        second = Connection(app, CLAUDE_CODE, origin=url)
        approval.route(CLAUDE_CODE + "?*", callback)
        approval.goto(second.location)
        expect(approval.get_by_role("combobox", name="Your agent")).to_have_value(
            page.request.get(url + "/browser/session").json()["projects"][0]["agents"][0][
                "actor_id"
            ]
        )
        approval.get_by_role("combobox", name="Your agent").select_option(value="")
        approval.get_by_label("Name your agent").fill("Wren")
        approval.get_by_text("Allow more than reading").click()
        approval.get_by_label("Post messages and propose tasks").check()
        snapshot(approval, "stacks-claude")
        approval.get_by_role("button", name="Cancel").click()
        approval.get_by_text("Back in client.").wait_for()
        assert callbacks[-1] == {"state": second.args["state"], "error": "access_denied"}
        page.get_by_role("button", name="Disconnect Finch from Codex").click()
        page.get_by_role("button", name="Disconnect", exact=True).click()
        expect(page.locator("#agents .connected-agent")).to_have_count(0)
        assert (
            app.post(
                "/mcp", headers={"Authorization": "Bearer " + tokens["access_token"]}
            ).status_code
            == 401
        )
    page.get_by_role("button", name="My projects").click()
    page.get_by_role("button", name=TITLE).click()
    expect(page.locator("#page h1")).to_be_visible()
    page.get_by_role("button", name="Sign out").click()
    expect(page.get_by_text("Continue as Mina Chen")).to_be_visible()
    assert not page.evaluate("sessionStorage.length + localStorage.length")
    assert not errors, errors
    context.close()


if __name__ == "__main__":
    with rehearsal() as (url, dsn), sync_playwright() as playwright:
        browser = playwright.chromium.launch(executable_path=os.getenv("CHROME_BIN"))
        inspect(browser, url)
        check_invite(browser, url, dsn)
        # The normal page has no simulated account or token input.
        provider = uw.NetID("http://localhost", str(uuid4()), uw.secret())
        with server(dsn, portal=provider, host="localhost") as site:
            page = browser.new_page(viewport={"width": 1280, "height": 885})
            page.goto(site)
            expect(page.get_by_role("button", name="Sign in with UW NetID")).to_be_visible()
            expect(page.get_by_label("Access token")).to_be_hidden()
            expect(page.get_by_text("Continue as Mina Chen")).to_have_count(0)
            fits(page)
            snapshot(page, "uw-signin")
        browser.close()
