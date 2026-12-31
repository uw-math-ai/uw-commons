"""Optional end-to-end check. Use a clean Chromium profile and a disposable project."""

import os
from pathlib import Path

from playwright.sync_api import expect, sync_playwright

from examples.localhost import rehearsal
from examples.rehearse import demonstrate


def snapshot(page, name):
    if directory := os.getenv("BOARD_SCREENSHOTS"):
        page.screenshot(path=Path(directory) / f"{name}.png", full_page=True)


def check_page(url, people, accept):
    errors = []
    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(executable_path=os.getenv("CHROME_BIN"))
        page = browser.new_page(viewport={"width": 1230, "height": 960})
        page.on("pageerror", lambda error: errors.append(str(error)))
        page.set_default_timeout(4000)
        page.goto(url)

        def button(name):
            return page.get_by_role("button", name=name, exact=True)

        def enter(token):
            page.get_by_label("Access token").fill(token)
            button("Open board").click()
            expect(page.get_by_text("Checkpoints (2)")).to_be_visible()
            expect(page.locator("#notice")).to_be_hidden()

        snapshot(page, "sign-in")
        enter(people["Mina"])
        expect(page.get_by_text("Review this submission")).to_have_count(0)
        expect(page.get_by_text("Make a decision")).to_have_count(0)
        button("Sign out").click()
        expect(page.get_by_text("What Mina will do")).to_have_count(0)
        expect(page.get_by_label("Access token")).to_have_value("")
        enter(people["Mentor"])
        snapshot(page, "review")
        page.get_by_text("Checkpoints (2)").click()
        expect(page.get_by_text("Pip ·", exact=False).first).to_be_visible()
        page.get_by_text("Review this submission").click()
        page.get_by_label("Your recommendation").select_option(
            "approve" if accept else "request_changes"
        )
        page.get_by_label("What did you check?").fill("I repeated the counts.")
        page.get_by_label("Where can someone else verify it?").fill(
            "Use four and eight distinct items."
        )
        button("Preview review").click()
        button("Go back").click()
        expect(page.locator("#confirm")).to_be_hidden()
        button("Preview review").click()
        button("Post review").click()
        expect(page.get_by_text("Review this submission")).to_have_count(0)
        page.get_by_text("Make a decision").click()
        if not accept:
            expect(page.locator('option[value="accepted"]')).to_have_count(0)
        page.get_by_label("What should the team do?").select_option(
            "accepted" if accept else "returned"
        )
        page.get_by_label("Explain your decision").fill("The comparison was useful.")
        button("Preview decision").click()
        snapshot(page, "decision")
        button("Accept this answer" if accept else "Return for changes").click()
        expect(page.locator(".task-state")).to_have_text("Accepted" if accept else "Open")
        page.set_viewport_size({"width": 375, "height": 812})
        snapshot(page, "mobile")
        assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth")
        button("New thread").click()
        page.get_by_label("Title").fill("Next step")
        markup = "<img src=x onerror=alert(1)>"
        page.get_by_label("What should the team know?").fill(markup)
        button("Post thread").click()
        expect(page.get_by_text(markup, exact=True)).to_be_visible()
        expect(page.locator("img")).to_have_count(0)
        page.get_by_text("Ask for help with a task").click()
        for field in page.locator("details[open] textarea").all():
            field.fill("Locate the page.")
        button("Post task").click()
        expect(page.locator(".task-state")).to_have_text("Open")
        page.reload()
        expect(page.get_by_label("Access token")).to_have_value("")
        assert not page.evaluate("sessionStorage.length + localStorage.length")
        assert not errors, errors
        browser.close()


if __name__ == "__main__":
    for accept in [False, True]:
        with rehearsal() as (url, tokens):

            def inspect(address, token, outcome=accept):
                check_page(address, tokens, outcome)

            task, _ = demonstrate(url, tokens, review=inspect)
            assert task["state"] == ("accepted" if accept else "open")
