"""Inspect one UW Commons revision. The board itself never gets a GitHub credential."""

import argparse
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
REPO = "uw-math-ai/uw-commons"
WEB = f"https://github.com/{REPO}"
REVISION = "850430763c4104559cc3daa62a84b7d38a6812ae"
MANIFEST = "formalizations/klee-minty-vertices.json"
FACES = "UWCommons/KleeMinty/Faces.lean"
COMMENT = 7628891038
REVIEW = f"{WEB}/pull/469#issuecomment-{COMMENT}"


def fetch(path, *, pages=False):
    """Only the operator's local client calls the GitHub CLI. Every request is a GET."""
    cmd = ["gh", "api", "--hostname", "github.com", "--method", "GET", f"repos/{REPO}/{path}"]
    if pages:
        cmd.extend(["--paginate", "--slurp"])
    response = json.loads(
        subprocess.check_output(cmd, text=True, timeout=30, stderr=subprocess.DEVNULL)
    )
    return [item for page in response for item in page] if pages else response


def report(number, *, historical=False, read=fetch):
    """Use the repository tracker's rules for the build and the two verdicts."""
    if number <= 0 or (historical and number != 469):
        raise ValueError("The historical example uses pull request 469.")
    # Import from this installation. Never import code from the revision being checked.
    sys.path.insert(0, str(ROOT / "scripts"))
    try:
        from formalization_progress import current_build, verdicts
    finally:
        sys.path.pop(0)
    author = tomllib.loads((ROOT / "roadmaps/progress.toml").read_text())["review_author"]

    def pull():
        data = read(f"pulls/{number}")
        if data["number"] != number or data["base"]["repo"]["full_name"] != REPO:
            raise ValueError("Unexpected repository or pull request.")
        if not re.fullmatch("[a-f0-9]{40}", data["head"]["sha"]):
            raise ValueError("Missing commit.")
        return data

    source = f"{WEB}/pull/{number}"
    try:
        head = REVISION if historical else pull()["head"]["sha"]
        checks = read(f"commits/{head}/check-runs?check_name=Build%20project&filter=latest")
        check = current_build(checks["check_runs"], head)
        if historical:
            comments = [read(f"issues/comments/{COMMENT}")]
        else:
            comments = read(f"issues/{number}/comments?per_page=100", pages=True)
        comments = [c for c in comments if c["html_url"] == f"{source}#issuecomment-{c['id']}"]
        if historical:
            comments = [c for c in comments if c["id"] == COMMENT]
        decisions, link = verdicts(comments, head, author)
        result = {
            "pull_request": source,
            "revision": head,
            "build": (check["conclusion"] or "running") if check else "missing",
            "build_url": check["details_url"] if check else None,
            "reviews": decisions,
            "review_url": link,
        }
        if historical:
            return {"status": "historical", **result}
        latest = pull()
        if latest["head"]["sha"] != head:
            return {
                "status": "changed",
                "pull_request": source,
                "checked_revision": head,
                "current_revision": latest["head"]["sha"],
            }
        return {
            "status": "current",
            **result,
            "merged_at": latest["merged_at"],
            "state": latest["state"],
            "draft": latest["draft"],
            "on_hold": any(label["name"] == "automation:hold" for label in latest["labels"]),
        }
    except (OSError, subprocess.SubprocessError, KeyError, ValueError, TypeError):
        return {"status": "unknown", "pull_request": source}


def source_comparison(repository: Path, second: bool):
    def read(path):
        # Both file names and the revision are fixed here, independent of messages.
        try:
            return subprocess.check_output(
                ["git", "-C", str(repository), "show", f"{REVISION}:{path}"],
                text=True,
                stderr=subprocess.DEVNULL,
                timeout=15,
            )
        except (subprocess.SubprocessError, OSError) as exc:
            raise ValueError(
                f"Could not read {path} at {REVISION}. Fetch the commit in this checkout."
            ) from exc

    record = json.loads(read(MANIFEST))
    results = [r for paper in record["papers"] for r in paper["results"]]
    entry = next((r for r in results if "combinatorial equivalence" in r["reference"]), None)
    if (
        record["scope"] != "paper"
        or len(results) != 11
        or entry is None
        or entry["file"] != FACES
        or not entry["declaration"].endswith(".nonempty_convex_face_iff_existsUnique")
    ):
        raise ValueError(
            "The completion record differs from the cited version. Check the revision."
        )
    finding = (
        f"The completion record claims the paper and lists {len(results)} results. "
        "The entry for section 4 cites nonempty_convex_face_iff_existsUnique, "
        "which identifies each nonempty face by its bounds."
    )
    if second:
        text = "\n".join(read(FACES).splitlines()[151:190])
        for fragment in (
            "theorem coordinateFace_subset_iff ",
            "specifiedBounds b ⊆ specifiedBounds a",
            "theorem nonempty_convex_face_iff_existsUnique ",
        ):
            if fragment not in text:
                raise ValueError("The cited declaration could not be located.")
        finding += (
            " The separate theorem coordinateFace_subset_iff describes inclusion. "
            "For partial assignments a and b of coordinate bounds, the face for a lies in "
            "the face for b precisely when a specifies every bound that b specifies."
        )
    return {
        "inputs": [REVISION, MANIFEST, FACES],
        "location": f"{WEB}/blob/{REVISION}/{FACES}#L152-L190\n{REVIEW}",
        "steps": f"Run git show {REVISION}:{MANIFEST}. Read the entry for section 4. "
        f"Compare lines 152–190 in git show {REVISION}:{FACES}.",
        "observation": finding,
        "limitations": "We inspected the citations. We did not build Lean or decide the scope of the paper.",
        "next_step": "Leave the wording to Mina."
        if second
        else "Check the inclusion theorem in Faces.lean.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("number", type=int, help="Pull request number in UW Commons.")
    parser.add_argument(
        "--historical", action="store_true", help="Read the cited revision of pull request 469."
    )
    args = parser.parse_args()
    result = report(args.number, historical=args.historical)
    print(json.dumps(result, indent=2))
    if result["status"] in ("unknown", "changed"):
        raise SystemExit("Check GitHub again before making a decision.")


if __name__ == "__main__":
    main()
