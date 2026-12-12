"""Render the public roadmap tracker from Git and GitHub evidence."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import tomllib
from urllib.parse import urlencode

from formalization_scope import EXPECTED_LEAN_LINES, MIN_LEAN_LINES, git, measure_scope

START = "<!-- uw-commons-formalization-progress:start -->"
END = "<!-- uw-commons-formalization-progress:end -->"
REVIEW = re.compile(r"^\*\*(Fidelity|Library)\*\* — (approve|request changes|block)$", re.M)


def api(repo, path, fields=None, paginate=False):
    command = ["gh", "api", f"repos/{repo}/{path}"]
    if paginate:
        command += ["--paginate", "--slurp"]
    if fields is not None:
        command += ["--method", "PATCH", "--input", "-"]
    response = json.loads(subprocess.check_output(
        command, input=None if fields is None else json.dumps(fields), text=True,
    ))
    return [entry for page in response for entry in page] if paginate else response


def linked(text, url):
    return f"[{text}]({url})"


def verdicts(comments, head, author):
    marker = re.compile(rf"^<!-- uw-commons-review:{re.escape(head)}-\d+-[a-f0-9]+ -->\n")
    for comment in sorted(comments, key=lambda item: item["id"], reverse=True):
        body = comment["body"]
        if comment["user"]["login"].casefold() != author.casefold() or not marker.match(body):
            continue
        outcomes = {}
        for role, decision in REVIEW.findall(body):
            outcomes.setdefault(role, decision)
        if set(outcomes) == {"Fidelity", "Library"}:
            return outcomes, comment["html_url"]
    return {}, None


def current_build(checks, head):
    return max(
        (check for check in checks if check["head_sha"] == head
         and check["app"]["slug"] == "github-actions" and check["name"] == "Build project"),
        key=lambda check: check["id"], default=None,
    )


def current_pr(repo, branch):
    query = urlencode({"head": f"{repo.split('/')[0]}:{branch}", "base": "main",
                       "state": "all", "sort": "created", "direction": "desc", "per_page": 100})
    pulls = api(repo, f"pulls?{query}", paginate=True)
    return max(
        (pr for pr in pulls if (pr["head"]["repo"] or {}).get("full_name") == repo),
        key=lambda pr: (pr["state"] == "open", bool(pr["merged_at"]), pr["number"]),
        default=None,
    )


def pr_lines(pr):
    head = pr["head"]["sha"]
    git("fetch", "--quiet", "--no-tags", "origin", f"refs/pull/{int(pr['number'])}/head")
    if git("rev-parse", "FETCH_HEAD").strip() != head:
        raise RuntimeError(f"PR #{pr['number']} changed while collecting its snapshot")
    base = git("merge-base", "HEAD", head).strip()
    size, _, _ = measure_scope(base, head)
    return f"{size:,}"


def target_row(repo, target, author):
    url = f"https://github.com/{repo}"
    roadmap = linked(target["title"], f"{url}/blob/main/roadmaps/{target['roadmap']}")
    earlier = linked(f"#{target['earlier_pr']}", f"{url}/pull/{target['earlier_pr']}")
    label = [roadmap, target["milestone"], earlier]
    landed = bool(git("ls-tree", "HEAD", "--", target["capstone"]).strip())
    pr = current_pr(repo, target["branch"])
    if not pr or pr["state"] != "open":
        ref = linked(f"#{pr['number']}", pr["html_url"]) if pr else "—"
        state = "On main" if landed else ("PR closed" if pr else "Awaiting public PR")
        size = "—"
        if pr and pr["merged_at"] and landed:
            commit = pr["merge_commit_sha"]
            size = f"{measure_scope(f'{commit}^', commit)[0]:,}"
        return [*label, ref, state, "—", "—", size]
    head, number = pr["head"]["sha"], pr["number"]
    ref = linked(f"#{number} · `{head[:7]}`", pr["html_url"])
    checks = api(repo, f"commits/{head}/check-runs?check_name=Build%20project&filter=latest")["check_runs"]
    check = current_build(checks, head)
    if check:
        conclusion = check["conclusion"]
        ci = linked(conclusion.replace("_", " ").capitalize() if conclusion else "Running",
                    check["details_url"])
    else:
        conclusion, ci = None, "Pending"
    comments = api(repo, f"issues/{number}/comments?per_page=100", paginate=True)
    decisions, review_url = verdicts(comments, head, author)
    if decisions:
        wording = {"approve": "approved", "request changes": "requested changes", "block": "blocked"}
        text = " / ".join(f"{role} {wording[decisions[role]]}" for role in ("Fidelity", "Library"))
        review = linked(text, review_url)
    else:
        review = "Pending"
    if landed:
        state = "On main"
    elif any(label["name"] == "automation:hold" for label in pr["labels"]):
        state = "On hold"
    elif pr["draft"]:
        state = "Draft"
    elif conclusion is None:
        state = "Awaiting CI"
    elif conclusion != "success":
        state = "CI needs attention"
    elif decisions and any(value != "approve" for value in decisions.values()):
        state = "Changes requested"
    elif decisions:
        state = "Reviews approved"
    else:
        state = "Awaiting review"
    return [*label, ref, state, ci, review, pr_lines(pr)]


def merged_stats():
    counts = []
    for sha in git("log", "--first-parent", "--format=%H", "HEAD", "--", "formalizations").splitlines():
        size, _, records = measure_scope(f"{sha}^", sha)
        if size and records:
            counts.append(size)
    return len(counts), sum(counts)


def average(count, total):
    if not count:
        return "—"
    tenths = (total * 10 + count // 2) // count
    return f"{tenths // 10:,}.{tenths % 10}"


def render(repo):
    settings = tomllib.loads(Path("roadmaps/progress.toml").read_text())
    rows = [target_row(repo, target, settings["review_author"]) for target in settings["targets"]]
    count, total = merged_stats()
    lines = [
        "## Roadmap progress",
        "",
        "| Roadmap | Current scope | Earlier result | Current PR | Status | Lean CI | Latest review on this commit | Added Lean code lines |",
        "| --- | --- | --- | --- | --- | --- | --- | ---: |",
        *("| " + " | ".join(row) + " |" for row in rows),
        "",
        "## Submission size",
        "",
        "| Metric | Value |",
        "| --- | ---: |",
        f"| Merged contributions with completion records | {count:,} |",
        f"| Added Lean code lines in those contributions | {total:,} |",
        f"| Average added Lean code lines per contribution | {average(count, total)} |",
        f"| Minimum added Lean code lines per PR | {MIN_LEAN_LINES:,} |",
        f"| Target average added Lean code lines per PR | {EXPECTED_LEAN_LINES:,} |",
        "",
        "The line counts use the same rules as Lean CI. The merged totals use first-parent changes "
        "on `main` that add Lean code and add or update a completion record.",
        "The tracker reflects public PRs and the contents of `main`. Work saved privately by a worker "
        "appears here once a PR is opened.",
        "",
        f"Updated daily by the [Formalization progress workflow](https://github.com/{repo}/actions/workflows/formalization-progress.yml).",
    ]
    return "\n".join(lines)


def merge_body(previous, snapshot):
    if previous.count(START) != 1 or previous.count(END) != 1:
        raise ValueError("Expected one start and one end marker in the tracker issue")
    before, remainder = previous.split(START, 1)
    if END in before:
        raise ValueError("Tracker markers are out of order")
    _, after = remainder.split(END, 1)
    return f"{before}{START}\n{snapshot}\n{END}{after}"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("repo")
    parser.add_argument("--issue", type=int, help="Update an existing tracker issue")
    args = parser.parse_args()
    snapshot = render(args.repo)
    if args.issue is None:
        print(f"{START}\n{snapshot}\n{END}")
        return
    path = f"issues/{args.issue}"
    issue = api(args.repo, path)
    body = merge_body(issue["body"] or "", snapshot)
    if body == issue["body"]:
        print("The issue already matches the repository snapshot.")
        return
    api(args.repo, path, {"body": body})
    print(f"Updated {issue['html_url']}")


if __name__ == "__main__":
    main()
