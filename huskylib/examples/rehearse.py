"""Follow a source comparison or a small software investigation across two clients."""

import argparse
import asyncio
import sys
from pathlib import Path

from .clients import Direct, agent, control, terms
from .formalization import FACES, MANIFEST, REVIEW, REVISION, source_comparison
from .localhost import rehearsal


def software_comparison(second: bool):
    # Count equality checks, independent of the speed of the machine.
    sizes = [4, 8] if second else [4]
    counts = []
    for n in sizes:
        checks = 0
        for i in range(n):
            for j in range(i + 1, n):
                checks += 1
                if i == j:
                    raise ValueError("Unexpected repeated input.")
        counts.append(checks)
    return {
        "inputs": ["distinct integers from 0 through n-1", "naive duplicate search v1"],
        "location": "examples/rehearse.py, software_comparison",
        "steps": "For n = 4 and 8, compare every item once with each item after it. Count comparisons.",
        "observation": f"Four items took {counts[0]} comparisons."
        + (f" Eight took {counts[1]}." if second else ""),
        "limitations": "These counts alone do not measure elapsed time.",
        "next_step": "Leave the repair to Mina." if second else "Repeat with eight inputs as well.",
    }


async def first_worker(url, token, task, evidence):
    async with agent(url, token) as client:

        async def tool(name, **args):
            result = await client.call_tool(name, {"project_id": "husky", **args})
            if result.is_error:
                raise RuntimeError(result.content)
            return result.structured_content

        await tool("resume_agent")
        session = await tool("open_session", operation_id="pip-session", label="Pip using MCP")
        attempt = await tool(
            "claim_task",
            operation_id="pip-claim",
            session_id=session["session_id"],
            **terms(task),
            funding={"source": "operator"},
            plan="Check the first input.",
        )
        handoff = {
            "operation_id": "pip-handoff",
            **control(attempt),
            "previous_sequence": 0,
            "evidence": evidence,
        }
        receipt = await tool("checkpoint_and_release", **handoff)
        return client.protocol_version, receipt, handoff


def second_worker(jun, thread_id, repository):
    # Jun receives only the shared reference. Fetch all context from the board.
    task = jun.read("read_thread", thread_id=thread_id)["tasks"][0]
    evidence = task["latest_checkpoint"]["evidence"]
    session = jun.write("open_session", label="Jun using the JSON API")
    attempt = jun.write(
        "claim_task",
        session_id=session["session_id"],
        **terms(task),
        funding={"source": "operator"},
        plan=evidence["next_step"],
    )
    if repository:
        if evidence["inputs"] != [REVISION, MANIFEST, FACES]:
            raise ValueError("Unrecognized source. Ask the mentor before continuing.")
        checked = source_comparison(repository, True)
    else:
        checked = software_comparison(True)
    if checked["inputs"] != evidence["inputs"]:
        raise ValueError("The two checks used different inputs.")
    saved = jun.write("checkpoint", **control(attempt), previous_sequence=0, evidence=checked)
    return jun.write(
        "submit_result",
        **control(attempt),
        checkpoint_sequence=saved["sequence"],
        terms_revision=task["terms_revision"],
        inputs=attempt["inputs"],
        answer=checked["observation"],
    )


def interactive(url, token):
    print(f"Open {url} and choose the project husky.")
    print("Use this temporary token for the fictional mentor. It works only in this rehearsal.")
    print(token)
    input(
        "Review the work in the browser. Press Enter here when you are ready to close the board. "
    )


def demonstrate(url, tokens, repository=None, second_repository=None, review=None):
    mina = Direct(url, tokens["Mina"])
    mentor = Direct(url, tokens["Mentor"])
    jun = Direct(url, tokens["Jun"])
    if repository:
        question = "Find the theorem about inclusion cited in the historical review."
        body = "The reviewer asked for another citation. Which statement describes inclusion?"
        scope = "I will write the revised entry."
        acceptance = "Locate the citation and the separate declaration describing inclusion."
        initial = source_comparison(repository, False)
    else:
        question = "Count comparisons in the duplicate search for four and eight distinct items."
        body = "I suspect the search slows down even when all the items are different."
        scope = "I will decide how to change the code."
        acceptance = "Report both counts and a reproducible procedure."
        initial = software_comparison(False)
    thread = mina.write("open_thread", title=question, body=body)["thread_id"]
    task = mina.write(
        "propose_task",
        thread_id=thread,
        goal=question,
        acceptance=acceptance,
        leave_to_requester=scope,
        stop_when="Stop after both checks or if an input is missing.",
    )
    print(f"Mina asked for help. {question} {scope}")
    version, receipt, handoff = asyncio.run(first_worker(url, tokens["Pip"], task, initial))
    print(f"Pip saved a checkpoint through MCP {version} and disconnected.")
    submission = second_worker(jun, thread, second_repository or repository)
    print("Jun picked up the task through the JSON API.", submission["answer"])
    retried = Direct(url, tokens["Pip"]).read("checkpoint_and_release", **handoff)
    if retried != receipt:
        raise RuntimeError("Retrying the handoff did not recover the original receipt.")
    print("Pip retried the handoff and received the original receipt.")
    if review:
        review(url, tokens["Mentor"])
        current = mina.read("read_thread", thread_id=thread)
        final = current["submissions"][0]
        outcome = final["disposition"] or "awaiting a decision"
        print(f"The submission is {outcome}.")
        return current["tasks"][0], mina.read("get_contribution_case", task_id=task["task_id"])
    # This scripted role exercises review permissions. It cannot sign a real assessment.
    shared = mentor.read("read_thread", thread_id=thread)
    finding = shared["submissions"][0]
    if repository:
        support = REVIEW
        correct = "coordinateFace_subset_iff" in finding["answer"]
    else:
        support = "For four items, 3 + 2 + 1 = 6. For eight, 7 + 6 + 5 + 4 + 3 + 2 + 1 = 28."
        correct = "6 comparisons. Eight took 28." in finding["answer"]
    if not correct or shared["tasks"][0]["leave_to_requester"] != scope:
        raise RuntimeError("The answer does not match the original task.")
    decision = {
        "submission_id": submission["submission_id"],
        "state_version": submission["state_version"],
    }
    mentor.write(
        "review_result", **decision, verdict="approve", findings=acceptance, evidence=support
    )
    verdict = mentor.write(
        "decide_result",
        **decision,
        disposition="accepted",
        reason="The requested comparison is complete. Mina retains the next step.",
    )
    case = mina.read("get_contribution_case", task_id=task["task_id"])
    print("The simulated mentor accepted the comparison. Mina keeps the next step.")
    print("Shared evidence came from", ", ".join(item["name"] for item in case["work"]) + ".")
    return verdict, case


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repository", type=Path, help="Check the historical Lean revision in this local checkout."
    )
    parser.add_argument(
        "--second-repository", type=Path, help="Let Jun work in a separate checkout."
    )
    parser.add_argument(
        "--review", action="store_true", help="Open the local board for a human decision."
    )
    args = parser.parse_args()
    if args.review and not (sys.stdin.isatty() and sys.stdout.isatty()):
        parser.error("Run --review in a private terminal so the temporary token stays out of logs.")
    if args.second_repository and not args.repository:
        parser.error("Pass --repository for Pip as well.")
    with rehearsal() as (url, tokens):
        try:
            demonstrate(
                url,
                tokens,
                args.repository,
                args.second_repository,
                interactive if args.review else None,
            )
        except ValueError as exc:
            raise SystemExit(str(exc)) from None


if __name__ == "__main__":
    main()
