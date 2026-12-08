"""Validate the published JSON Lines and the generated coverage manifest."""

import argparse
from collections import Counter
import json
from pathlib import Path

from records import valid_url


def verify(root):
    manifest = json.loads((root / "coverage.json").read_text())
    seen = set()
    related_ids = set()
    files = {}
    types = Counter()
    sources = Counter()
    bases = Counter()
    links = Counter()
    for path in sorted((root / "records").glob("*.jsonl")):
        count = 0
        ordered = []
        with path.open(encoding="utf-8") as lines:
            for count, line in enumerate(lines, 1):
                row = json.loads(line)
                identifier = row["id"]
                assert identifier not in seen, (path, count, identifier)
                assert row["title"].strip(), (path, count, "empty title")
                assert isinstance(row["authors"], list) and all(a.strip() for a in row["authors"])
                year = row["year"]
                shard = f"{year // 10 * 10}s" if year else "undated"
                assert path.stem == shard, (path, count, year)
                ordered.append((year or 0, row["title"].casefold(), identifier))
                assert len(row["links"]) == len(set(row["links"]))
                assert all(valid_url(u) for u in row["links"]), (path, count, row["links"])
                for related in row.get("related_works", ()):
                    assert related["id"] != identifier and related["basis"] and valid_url(related["url"])
                    assert related["url"] not in row["links"], (path, count, related)
                    related_ids.add(related["id"])
                assert row["evidence"] and all(
                    e["source"] and e["basis"] and valid_url(e["url"]) for e in row["evidence"]
                ), (path, count, "missing evidence")
                seen.add(identifier)
                types[row["type"]] += 1
                sources.update({e["source"] for e in row["evidence"]})
                bases.update({e["basis"] for e in row["evidence"]})
                links["work_url" if row["links"] else
                      "venue_only" if row["venue"] else "citation_only"] += 1
        assert ordered == sorted(ordered), path
        files[path.name] = count
    assert manifest["files"] == files
    assert len(seen) == manifest["records"]
    assert related_ids <= seen, related_ids - seen
    assert manifest["records_by_type"] == dict(types)
    assert manifest["records_by_source"] == dict(sources)
    assert manifest["records_by_evidence"] == dict(bases)
    assert manifest["link_coverage"] == dict(links)
    partial = sorted(k for k, v in manifest["sources"].items() if v.get("complete") is False)
    assert partial == manifest.get("partial_sources", [])
    for key in partial:
        source = manifest["sources"][key]
        assert 0 < source["retrieved"] < source["reported"], key
    if partial:
        print(f"Coverage includes {len(partial)} explicitly marked partial source slices.")
    print(f"Validated {len(seen):,} unique records in {len(files)} files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=Path(__file__).resolve().parents[1])
    verify(parser.parse_args().root)
