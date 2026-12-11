import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from formalization_scope import inspect_scope


class ScopeTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)

        def git(*args):
            return subprocess.check_output(["git", *args], cwd=self.root).decode()

        self.git = git
        self.git("init", "-q")
        self.git("config", "user.name", "CI test")
        self.git("config", "user.email", "test@example.invalid")
        self.git("commit", "--allow-empty", "-qm", "base")
        self.base = self.git("rev-parse", "HEAD").strip()
        mocked = patch("formalization_scope.git", git)
        mocked.start()
        self.addCleanup(mocked.stop)

    def put(self, path, content):
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(content)

    def commit(self):
        self.git("add", ".")
        self.git("commit", "-qm", "change")

    def test_library_scope_counts_code_and_checks_completion_record(self):
        source = "UWCommons/Example/Main.lean"
        self.put(source, "/- outer /- inner -/\nignored\n-/\n" + "example : True := trivial\n" * 999)
        self.commit()
        with self.assertRaisesRegex(ValueError, "adds 999 Lean code lines"):
            inspect_scope(self.base, "HEAD")
        self.put(source, (self.root / source).read_text() + "theorem Example.main : True := trivial\n")
        self.commit()
        with self.assertRaisesRegex(ValueError, "completion record"):
            inspect_scope(self.base, "HEAD")
        self.put("formalizations/example.json", json.dumps({
            "scope": "theorem",
            "papers": [{
                "citation": "Fixture",
                "source": "https://example.org/paper",
                "results": [{"reference": "Theorem 1", "declaration": "Example.main", "file": source}],
            }],
        }))
        self.commit()
        report = inspect_scope(self.base, "HEAD")
        self.assertEqual(report["added_lean_lines"], 1000)
        self.assertEqual(report["results"][0]["name"], "Example.main")

    def test_unrelated_changes_pass(self):
        self.put("bibliography.yaml", "bibliography")
        self.commit()
        self.assertEqual(inspect_scope(self.base, "HEAD")["results"], [])


if __name__ == "__main__":
    unittest.main()
