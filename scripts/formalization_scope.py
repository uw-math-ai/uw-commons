"""Validate the size and completion evidence for new Lean contributions."""

import json
import re
import subprocess
import sys
from urllib.parse import urlsplit

MIN_LEAN_LINES = 1000
EXPECTED_LEAN_LINES = 50_000
SOURCE_NAME = re.compile(r"UWCommons(?:/[A-Za-z_][A-Za-z_0-9]*)+\.lean")
MANIFEST_NAME = re.compile(r"formalizations/[a-z][a-z0-9-]*\.json")
DECLARATION = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)+")
HUNK = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")
TOKEN = re.compile(r'--|/-|-/|"(?:[^"\\]|\\.)*"|\S')


def git(*args):
    return subprocess.check_output(["git", *args]).decode("utf-8")


def code_lines(source):
    depth = 0
    for number, line in enumerate(source.splitlines(), 1):
        has_code = False
        for token in TOKEN.finditer(line):
            value = token.group()
            if depth:
                if value == "/-":
                    depth += 1
                elif value == "-/":
                    depth -= 1
            elif value == "--":
                break
            elif value == "/-":
                depth = 1
            else:
                has_code = True
        if has_code:
            yield number


def added_lines(base, head, path, previous):
    options = ("diff", "--no-ext-diff", "--no-textconv", "--ignore-all-space", "--unified=0")
    if previous:
        before = git("rev-parse", f"{base}:{previous}").strip()
        after = git("rev-parse", f"{head}:{path}").strip()
        patch = git(*options, before, after)
    else:
        patch = git(*options, "--no-renames", base, head, "--", path)
    code = set(code_lines(git("show", f"{head}:{path}")))
    count = 0
    for line in patch.splitlines():
        if match := HUNK.match(line):
            start, length = int(match[1]), int(match[2] or "1")
            count += sum(number in code for number in range(start, start + length))
    return count


def text(data, field):
    value = data.get(field)
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"expected nonempty {field}")
    return value


def list_field(data, field):
    value = data.get(field)
    if not isinstance(value, list) or not value or any(not isinstance(entry, dict) for entry in value):
        raise ValueError(f"expected nonempty {field} objects")
    return value


def measure_scope(base, head):
    diff = iter(git(
        "diff", "--name-status", "-z", "--find-renames", base, head,
        "--", "UWCommons", "UWCommons.lean", "formalizations",
    ).split("\0")[:-1])
    sources = set()
    manifests = []
    renamed = {}
    for status in diff:
        path = next(diff)
        if status.startswith(("R", "C")):
            previous, path = path, next(diff)
            renamed[path] = previous
        if (path.startswith("UWCommons/") or path == "UWCommons.lean") and path.endswith(".lean") and status != "D":
            sources.add(path)
        if MANIFEST_NAME.fullmatch(path) and status != "D":
            manifests.append(path)
    if any(path != "UWCommons.lean" and not SOURCE_NAME.fullmatch(path) for path in sources):
        raise ValueError("unsupported Lean module path")
    size = sum(added_lines(base, head, path, renamed.get(path)) for path in sorted(sources))
    return size, sources, sorted(manifests)


def inspect_scope(base, head, minimum=MIN_LEAN_LINES):
    size, sources, manifests = measure_scope(base, head)
    if not sources and not manifests:
        return {"added_lean_lines": 0, "manifests": [], "results": []}
    if size < minimum:
        raise ValueError(
            f"Formalization adds {size:,} Lean code lines. A PR must add at least {minimum:,} "
            "and prove a complete significant theorem. Keep unfinished work on its branch."
        )
    if not manifests:
        raise ValueError("Add or update a formalizations/<slug>.json completion record.")
    results = []
    declarations = set()
    for path in manifests:
        try:
            manifest = json.loads(git("show", f"{head}:{path}"))
            if not isinstance(manifest, dict) or manifest.get("scope") not in ("paper", "theorem"):
                raise ValueError("scope must be paper or theorem")
            for paper in list_field(manifest, "papers"):
                text(paper, "citation")
                source = urlsplit(text(paper, "source"))
                if source.scheme != "https" or not source.netloc:
                    raise ValueError("source must be an HTTPS URL")
                for result in list_field(paper, "results"):
                    text(result, "reference")
                    declaration = text(result, "declaration")
                    source_file = text(result, "file")
                    if not DECLARATION.fullmatch(declaration) or declaration in declarations:
                        raise ValueError(f"invalid or duplicate Lean theorem name {declaration}")
                    if not SOURCE_NAME.fullmatch(source_file) or source_file not in sources:
                        raise ValueError(f"{declaration} must be in a changed library module")
                    declarations.add(declaration)
                    results.append({"name": declaration, "file": source_file, "manifest": path})
        except ValueError as error:
            raise ValueError(f"{path}: {error}") from error
    return {"added_lean_lines": size, "manifests": manifests, "results": results}


if __name__ == "__main__":
    try:
        if len(sys.argv) not in (3, 4):
            raise ValueError("Usage: formalization_scope.py BASE HEAD [MINIMUM]")
        print(json.dumps(inspect_scope(*sys.argv[1:3], *map(int, sys.argv[3:]))))
    except (ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
