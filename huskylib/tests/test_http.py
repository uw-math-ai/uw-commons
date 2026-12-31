import asyncio

from examples.clients import Direct, agent
from examples.localhost import server


def test_http_and_mcp(team):
    with server(team.dsn) as url:
        pip = Direct(url, team.people["Pip"]["token"])
        assert pip.read("get_brief")["name"] == "Pip"

        async def run():
            async with agent(url, pip.token) as client:
                available = {tool.name for tool in (await client.list_tools()).tools}
                assert "claim_task" in available
                assert "decide_result" not in available
                args = {
                    "project_id": "husky",
                    "operation_id": "one",
                    "title": "Compare editions",
                    "body": "Which pages?",
                }
                response = await client.call_tool("open_thread", args)
                assert not response.is_error, response
                return response.structured_content, args

        first, args = asyncio.run(run())
        assert pip.read("open_thread", **args) == first
        assert len(pip.read("list_work")["threads"]) == 1
        assert pip.call("decide_result", operation_id="try")[0] in (404, 422)


def test_one_volunteer_wins_across_interfaces(team):
    from examples.clients import terms

    task = team.task()
    session = team.session("Pip")
    other = team.session("Jun")
    params = {
        "project_id": "husky",
        "operation_id": "take",
        "funding": {"source": "operator"},
        "plan": "Find the earlier edition.",
        **terms(task),
    }
    with server(team.dsn) as url:
        jun = Direct(url, team.people["Jun"]["token"])

        async def run():
            async with agent(url, team.people["Pip"]["token"]) as client:
                first, second = await asyncio.gather(
                    client.call_tool("claim_task", {**params, "session_id": session}),
                    asyncio.to_thread(jun.call, "claim_task", **params, session_id=other),
                )
                return first.structured_content, second[1]

        results = asyncio.run(run())
        assert sum("receipt_id" in r for r in results) == 1
        assert sum(r.get("code") == "already_claimed" for r in results) == 1
        assert jun.read("read_thread", thread_id=task["thread_id"])["tasks"][0]["claim"]


def test_messages_and_corrections_retain_their_authors(team):
    thread = team.thread()
    original = team.write("Pip", "post", thread_id=thread, body="First edition, page 3")
    team.write("Jun", "post", thread_id=thread, body="Page 4", corrects=original["post_id"])
    team.write("Jun", "follow", thread_id=thread, enabled=True)
    assert team("Jun", "resume_agent")["follows"] == [{"thread_id": thread}]
    posts = team("Mentor", "read_thread", thread_id=thread)["posts"]
    assert [post["name"] for post in posts] == ["Mina", "Pip", "Jun"]
    assert posts[-1]["corrects"] == original["post_id"]
