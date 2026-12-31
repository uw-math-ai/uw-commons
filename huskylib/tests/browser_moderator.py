"""Check the lead's review controls in real Chromium with a disposable Discord destination."""

import os
from datetime import datetime, timedelta

from playwright.sync_api import expect, sync_playwright

from examples.database import database, schema
from examples.localhost import server
from tests.browser import snapshot
from tests.channel import Channel
from tests.conftest import Team


def check(dsn):
    team = Team(dsn)
    task = team.task(planned_minutes=20)
    channel = Channel(team, sources=[task["thread_id"]])
    channel.say("Give this task 14 more runner minutes.")
    channel.review()
    channel.send()
    channel.say("Check the second printing. I’ll write the proof.", mid="102")
    channel.review()
    channel.send()
    channel.say("Pause new work.", mid="103")
    channel.review()
    channel.send()
    with server(dsn) as url, sync_playwright() as playwright:
        browser = playwright.chromium.launch(executable_path=os.environ.get("CHROME_BIN"))
        page = browser.new_page(viewport={"width": 1240, "height": 1100})
        page.set_default_timeout(5000)
        errors = []
        page.on("pageerror", lambda err: errors.append(str(err)))
        page.goto(url + "/#thread=" + channel.thread + "&reply=board")

        def button(name):
            return page.get_by_role("button", name=name, exact=True)

        page.get_by_label("Access token").fill(team.people["Mentor"]["token"])
        button("Open board").click()
        expect(page.get_by_role("region", name="Task from Ari via Discord")).to_be_visible()
        expect(page.get_by_text("I’ll write the proof", exact=True)).to_be_visible()
        snapshot(page, "discord")
        page.get_by_text("Review the request", exact=True).click()
        page.get_by_label("Your decision").select_option("decline")
        page.get_by_label("What should the team know?").fill("The new source is available.")
        button("Preview response").click()
        button("Decline the request").click()
        expect(page.get_by_text("Review the request", exact=True)).to_have_count(0)
        expect(page.get_by_text("Mentor declined the request.", exact=False)).to_be_visible()
        page.get_by_text("Schedule a priority check").click()
        later = datetime.now() + timedelta(hours=1)
        page.get_by_label("When should the moderator check progress?").fill(
            later.strftime("%Y-%m-%dT%H:%M")
        )
        page.get_by_label("Who needs this work and why?").fill("The seminar starts at four.")
        button("Preview priority").click()
        button("Set priority").click()
        expect(page.get_by_text("The seminar starts at four.", exact=True).first).to_be_visible()
        button("Review a request for runner time").click()
        page.get_by_text("Review the request for time", exact=True).click()
        page.get_by_label("Your decision").select_option("yes")
        page.get_by_label("Explain the decision on the board").fill("Time for one check.")
        button("Preview extension").click()
        expect(page.get_by_text("14 minutes", exact=True)).to_be_visible()
        snapshot(page, "extension")
        button("Reserve minutes").click()
        expect(page.get_by_text("Review the request for time", exact=True)).to_have_count(0)
        expect(page.locator("#notice")).to_be_hidden()
        assert len(channel.sql("SELECT * FROM reservations")) == 1
        page.set_viewport_size({"width": 375, "height": 800})
        page.get_by_role("button", name="Compare editions", exact=False).click()
        expect(page.get_by_role("region", name="Task from Ari via Discord")).to_be_visible()
        snapshot(page, "discord-mobile")
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
        assert not errors, errors
        browser.close()


if __name__ == "__main__":
    with database() as url, schema(url) as dsn:
        check(dsn)
    print("Verified a human response, priority and extension on desktop and mobile.")
