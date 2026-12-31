import subprocess
import tomllib

import pytest

from examples.formalization import COMMENT, REPO, REVIEW, REVISION, ROOT, report, source_comparison


def snapshot(heads, *, reviewed=REVISION):
    revisions = iter(heads)
    author = tomllib.loads((ROOT / "roadmaps/progress.toml").read_text())["review_author"]
    comment = {
        "id": COMMENT,
        "html_url": REVIEW,
        "user": {"login": author},
        "body": f"<!-- uw-commons-review:{reviewed}-0-dd627d8c930f -->\n"
        "**Fidelity** — request changes\n\n**Library** — request changes",
    }

    def read(path, *, pages=False):
        if path == "pulls/469":
            return {
                "base": {"repo": {"full_name": REPO}},
                "number": 469,
                "head": {"sha": next(revisions)},
                "merged_at": None,
                "labels": [],
                "state": "open",
                "draft": False,
            }
        if path.startswith("commits/"):
            return {
                "check_runs": [
                    {
                        "id": 1,
                        "head_sha": REVISION,
                        "app": {"slug": "github-actions"},
                        "name": "Build project",
                        "conclusion": "success",
                        "details_url": "https://example.org/check",
                    }
                ]
            }
        if path == f"issues/comments/{COMMENT}":
            return comment
        assert pages and path.startswith("issues/469/comments")
        return [comment]

    return read


def test_historical_build_and_two_reviews():
    result = report(469, historical=True, read=snapshot([]))
    assert result["status"] == "historical" and result["revision"] == REVISION
    assert result["build"] == "success"
    assert result["reviews"] == {"Fidelity": "request changes", "Library": "request changes"}
    assert "merged_at" not in result


def test_never_apply_an_earlier_review_to_a_later_commit():
    current = "a" * 40
    result = report(469, read=snapshot([current, current]))
    assert result["status"] == "current" and result["revision"] == current
    assert result["reviews"] == {} and result["review_url"] is None
    assert result["build"] == "missing" and result["merged_at"] is None
    result = report(469, read=snapshot([REVISION, current]))
    assert result["status"] == "changed"
    assert "reviews" not in result and "build" not in result


def test_missing_sources_and_unavailable_reader(tmp_path):
    with pytest.raises(ValueError, match="Could not read"):
        source_comparison(tmp_path, False)

    def unavailable(*args, **kwargs):
        raise subprocess.TimeoutExpired("gh", 30)

    assert report(469, read=unavailable)["status"] == "unknown"
