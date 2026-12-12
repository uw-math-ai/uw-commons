import unittest

from formalization_progress import END, START, average, current_build, merge_body, verdicts


class ProgressTests(unittest.TestCase):
    def test_update_preserves_notes_and_repeats_without_changes(self):
        existing = f"Preamble\n{START}\nPrevious\n{END}\nManual notes."
        updated = f"Preamble\n{START}\nLatest\n{END}\nManual notes."
        self.assertEqual(merge_body(existing, "Latest"), updated)
        self.assertEqual(merge_body(updated, "Latest"), updated)
        with self.assertRaises(ValueError):
            merge_body(f"{END}\n{START}", "Latest")

    def test_review_is_current_and_from_the_authorized_account(self):
        def comment(number, head, author, verdict):
            body = (f"<!-- uw-commons-review:{head}-0-123abc -->\n"
                    f"**Fidelity** — {verdict}\n\n**Library** — {verdict}")
            return {"id": number, "body": body, "user": {"login": author}, "html_url": str(number)}

        comments = [
            comment(1, "current", "bot", "request changes"),
            comment(2, "older", "bot", "approve"),
            comment(3, "current", "user", "approve"),
        ]
        self.assertEqual(verdicts(comments, "current", "bot"),
                         ({"Fidelity": "request changes", "Library": "request changes"}, "1"))
        self.assertEqual(verdicts(comments, "new", "bot"), ({}, None))

    def test_current_check_ignores_old_heads_and_other_apps(self):
        base = {"name": "Build project", "head_sha": "current", "app": {"slug": "github-actions"}}
        older = dict(base, id=1, conclusion="success")
        latest = dict(base, id=2, conclusion=None)
        unrelated = [dict(base, id=3, head_sha="old"), dict(base, id=4, app={"slug": "other"})]
        self.assertEqual(current_build([latest, older, *unrelated], "current"), latest)

    def test_average_is_stable_when_history_is_empty(self):
        self.assertEqual(average(0, 0), "—")
        self.assertEqual(average(2, 2001), "1,000.5")


if __name__ == "__main__":
    unittest.main()
