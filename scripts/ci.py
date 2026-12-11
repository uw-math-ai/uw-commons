"""Assign every tracked library module to one CI shard."""

import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys


def shards():
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "UWCommons.lean", "UWCommons"]
    )
    sources = [p for p in os.fsdecode(tracked).split("\0") if p.endswith(".lean")]
    # Grow in powers of two so a change in capacity keeps half the assignments.
    desired = max(1, (len(sources) + 399) // 400)
    automatic = min(16, 1 << (desired - 1).bit_length())
    count = int(os.getenv("UW_COMMONS_CI_SHARDS") or automatic)
    if not 1 <= count <= 32:
        raise SystemExit("UW_COMMONS_CI_SHARDS must be between 1 and 32.")

    assignments = [[] for _ in range(count)]
    for source in sources:
        parts = PurePosixPath(source).parts
        if len(parts) == 1:
            assignments[0].append(source)
            continue
        # Keep modules for one paper together to share their import closure.
        project = parts[1] if len(parts) > 2 else PurePosixPath(parts[1]).stem
        digest = hashlib.sha256(project.encode()).digest()
        assignments[int.from_bytes(digest[:4], "big") % count].append(source)
    assignments[0].append("scripts/DependencySmoke.lean")
    return assignments


if __name__ == "__main__":
    assignments = shards()
    if sys.argv[1] == "matrix":
        print(json.dumps([i for i, sources in enumerate(assignments) if sources]))
    elif sys.argv[1] == "files":
        sys.stdout.buffer.write(b"".join(os.fsencode(p) + b"\0" for p in assignments[int(sys.argv[2])]))
    elif sys.argv[1] == "audit":
        print("module\nmeta import Lean")
        sources = assignments[int(sys.argv[2])]
        for source in sources:
            if not source.startswith("UWCommons"):
                continue
            segments = PurePosixPath(source).with_suffix("").parts
            if any(not segment.isidentifier() for segment in segments):
                raise SystemExit(f"Invalid Lean module path: {source}")
            module = ".".join(f"«{segment}»" for segment in segments)
            print(f"import all {module}")
        print(Path("scripts/AuditAxioms.lean").read_text())
        scope = json.loads(os.getenv("UW_COMMONS_FORMALIZATION") or '{"results":[]}')
        for result in scope["results"]:
            if result["file"] in sources:
                declaration = result["name"]
                module = ".".join(PurePosixPath(result["file"]).with_suffix("").parts)
                print(f"run_cmd verifyFormalizationTheorem `{declaration} `{module}")
    else:
        raise SystemExit("Usage: ci.py matrix | ci.py {files,audit} SHARD")
