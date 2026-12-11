"""Merge source snapshots and verified citations into searchable JSON Lines."""

import argparse
from collections import Counter, defaultdict
from datetime import date
import json
from pathlib import Path
import re
import xml.etree.ElementTree as ET
from urllib.parse import parse_qs, urlencode, urlsplit

from department_sources import department_records
from graduation_sources import mathematics_degrees
from harvest_researchworks import (ENDPOINT, SETS, SUBJECTS, search_result, subject_slug,
                                   subject_snapshot, subject_url)
from records import clean, evidence, identify, normalized, record, valid_url

CATALOG = Path(__file__).resolve().parents[1]
UW_ID = "https://openalex.org/I201448701"
PAPER_TYPES = {
    "article", "book", "book-chapter", "book-review", "conference-abstract",
    "conference-paper", "data-paper", "dissertation", "editorial", "erratum",
    "letter", "other", "preprint", "reference-entry", "report", "review", "software-paper",
}
RESEARCHWORKS_TYPES = {
    "article": "article", "book": "book", "book chapter": "book-chapter",
    "lecture notes": "lecture-notes", "other": "other", "preprint": "preprint",
    "technical report": "report", "thesis": "thesis",
}
THESIS_TYPES = {"thesis", "doctoral-dissertation", "dissertation", "masters-thesis",
                "undergraduate-thesis"}



UW_PRINTED = re.compile(r"\b(?:univ(?:ersity)?\.?\s+(?:of\s+)?washington(?!\s+and\s+lee)\b"
                        r"|(?:washington|uw)\.edu\b)", re.I)
MATHEMATICAL_UNITS = {
    "Applied Mathematics": r"\bapplied mathematics\b",
    "Mathematics": r"\b(?:dept\.?|department|division|school) (?:of )?(?:pure )?mathematics\b",
    "Mathematical Sciences": r"\bmathematical sciences\b",
    "Statistics": r"\b(?:dept\.?|department|division|school) (?:of )?statistics\b",
    "Biostatistics": r"\bbiostatistics\b",
    "Operations Research": r"\boperations research\b",
    "Quantitative Ecology": r"\bquantitative ecology\b",
    "Mathematics Education": r"\b(?:mathematics|math) education\b",
}


def printed_affiliations(authorships):
    """Require the institution and subject to occur in the same byline affiliation."""
    matches = []
    for author in authorships:
        units = {
            label for text in author.get("raw_affiliation_strings", []) if UW_PRINTED.search(text)
            for label, pattern in MATHEMATICAL_UNITS.items() if re.search(pattern, text, re.I)
        }
        if units:
            matches.append({"author": author["author"]["display_name"], "units": sorted(units)})
    return matches


def openalex_membership_snapshot(folder, pages, query):
    """Reconcile a complete ID enumeration with paged and per-work metadata."""
    membership = folder / "membership"
    membership_query = (membership / "query.txt").read_text().strip()
    original = parse_qs(urlsplit(query).query)
    refreshed = parse_qs(urlsplit(membership_query).query)
    paging_fields = {"cursor", "page", "per_page", "select", "sort"}
    original_criteria = {key: value for key, value in original.items() if key not in paging_fields}
    refreshed_criteria = {key: value for key, value in refreshed.items() if key not in paging_fields}
    if not original.get("filter") or original_criteria != refreshed_criteria:
        raise ValueError(f"{folder}: membership query must use the original search criteria")

    membership_pages = sorted(membership.glob("page-*.json"))
    identifiers = []
    counts = set()
    for page in membership_pages:
        data = json.loads(page.read_text())
        counts.add(data["meta"]["count"])
        identifiers.extend(work["id"] for work in data["results"])
    members = set(identifiers)
    if not membership_pages or counts != {len(members)} or len(members) != len(identifiers):
        raise ValueError(f"{folder}: membership enumeration is incomplete or contains duplicates")

    metadata = {}
    for page in pages:
        for work in json.loads(page.read_text())["results"]:
            if work["id"] in members:
                metadata.setdefault(work["id"], work)
    supplemental = sorted(membership.glob("work-W*.json"))
    for path in supplemental:
        work = json.loads(path.read_text())
        if work["id"] != f"https://openalex.org/{path.stem.removeprefix('work-')}":
            raise ValueError(f"{path}: supplemental metadata ID differs from the file name")
        if work["id"] not in members:
            raise ValueError(f"{path}: supplemental metadata is outside the membership enumeration")
        metadata[work["id"]] = work
    if missing := members - metadata.keys():
        raise ValueError(f"{folder}: metadata missing for {len(missing)} membership IDs")

    provenance = {
        "membership_query": membership_query,
        "membership_pages": len(membership_pages),
        "supplemental_work_files": len(supplemental),
    }
    return [metadata[identifier] for identifier in identifiers], provenance


def openalex_records(raw, coverage):
    profiles = json.loads((CATALOG / "author-windows.json").read_text())
    sources = [(p, None) for p in sorted(raw.iterdir())
               if p.is_dir() and p.name.startswith(("math-", "adjacent-"))]
    sources.extend((raw / "author-windows" / name, profile) for name, profile in profiles.items())
    if (raw / "departments").is_dir():
        sources.extend((folder, None) for folder in sorted((raw / "departments").iterdir())
                       if folder.is_dir())
    for folder, profile in sources:
        byline_query = folder.parent.name == "departments"
        accepted_byline = 0
        pages = sorted(folder.glob("page-*.json"))
        if not pages:
            continue
        query = (folder / "query.txt").read_text().strip()
        provenance = {}
        if (folder / "membership").is_dir():
            works, provenance = openalex_membership_snapshot(folder, pages, query)
            batches = [(len(works), works)]
        else:
            page_data = (json.loads(page.read_text()) for page in pages)
            batches = ((data["meta"]["count"], data["results"]) for data in page_data)
        expected = None
        seen = set()
        for expected, works in batches:
            for work in works:
                seen.add(work["id"])
                title = clean(work["display_name"])
                if work["type"] not in PAPER_TYPES or not any(c.isalpha() for c in title):
                    continue
                if profile and title.casefold().startswith(("questions and discussions", "recent publications")):
                    continue
                if title == "The October meeting of the American Mathematical Society" and work.get("publication_year") == 1898:
                    # Its venue report lists UW among attendees; the byline does not establish UW authorship.
                    continue
                authors = [a["author"]["display_name"] for a in work["authorships"]]
                matches = []
                for author in work["authorships"]:
                    institutions = [i["display_name"] for i in author["institutions"]
                                    if i["id"] == UW_ID or UW_ID in i.get("lineage", [])]
                    if institutions:
                        matches.append({"author": author["author"]["display_name"],
                                        "institutions": institutions})
                primary = work.get("primary_location") or {}
                source = primary.get("source") or {}
                topic = work.get("primary_topic") or {}
                field = (topic.get("field") or {}).get("id", "").rsplit("/", 1)[-1]
                links = [work.get("doi"), primary.get("landing_page_url")]
                for loc in [work.get("best_oa_location"), *work.get("locations", [])]:
                    if not loc:
                        continue
                    landing = loc.get("landing_page_url")
                    if loc.get("is_oa") or identify(landing):
                        links.extend((landing, loc.get("pdf_url")))
                classification = (
                    "math-primary" if field == "26" else "math-secondary"
                    if folder.name.startswith("math-") else "math-adjacent"
                )
                detail = {k: clean(v) for k, v in (work.get("biblio") or {}).items() if clean(v)}
                if publisher := clean(source.get("host_organization_name")):
                    detail["publisher"] = publisher
                if label := clean(topic.get("display_name")):
                    detail["primary_topic"] = label
                if work.get("is_authors_truncated"):
                    detail["author_list_truncated"] = True
                if byline_query:
                    unit_matches = printed_affiliations(work["authorships"])
                    if not unit_matches:
                        continue
                    accepted_byline += 1
                    proof = evidence("openalex-math-byline", work["id"], "printed-math-affiliation",
                                     authorships=unit_matches,
                                     classification="departmental-mathematics-candidate")
                elif profile:
                    proof = evidence("openalex-author-window", work["id"], "appointment-window",
                                     author=profile["author"], appointment_sources=profile["sources"],
                                     first_year=profile["first"], last_year=profile["last"])
                else:
                    proof = evidence("openalex", work["id"], "indexed-affiliation",
                                     classification=classification, authorships=matches)
                yield record(work["id"].rsplit("/", 1)[-1], work["display_name"], authors,
                             work.get("publication_year"), work["type"], source.get("display_name"),
                             [proof], links, **detail)
        source_key = f"department-{folder.name}" if byline_query else folder.name
        coverage[source_key] = {
            "source": "openalex-math-byline" if byline_query else
            "openalex-author-window" if profile else "openalex",
            "query": query, "reported": expected,
            "retrieved": len(seen), "pages": len(pages), "complete": len(seen) == expected,
            **provenance,
        }
        if byline_query:
            coverage[source_key]["same_author_uw_math_match"] = accepted_byline


def year_from(value):
    if len(value) >= 4 and value[:4].isdigit():
        return int(value[:4])
    return None


def repository_record(info, handle, source, links=(), *, undergraduate=False, fallback_type=None):
    title = next(iter(info["title"]), "")
    kind = RESEARCHWORKS_TYPES.get(next(iter(info["type"]), "").lower(), fallback_type)
    if not title or not kind:
        return None
    note = next(iter(info["description"]), "")
    if kind == "thesis":
        if undergraduate:
            kind = "undergraduate-thesis"
        elif "ph.d" in note.lower() or re.search(r"thesis \(doctor", note, re.I):
            kind = "doctoral-dissertation"
        elif any(x in note.lower() for x in ("m.s.", "m.a.", "master")):
            kind = "masters-thesis"
    links = list(links) + [u.replace("http://hdl.handle.net/", "https://hdl.handle.net/")
                           for u in info["identifier.uri"]]
    for doi in info["identifier.doi"]:
        links.append(doi if valid_url(doi) else "https://doi.org/" + doi)
    year = next(iter(info["date.submitted"] or info["date.issued"]), "")
    venue = next(iter(info["publisher"]), None)
    extra = {"degree": note} if kind in THESIS_TYPES and note else {}
    if info["contributor.advisor"]:
        extra["advisors"] = info["contributor.advisor"]
    return record("rw:" + handle, title, info["contributor.author"] or info["creator"],
                  year_from(year), kind,
                  venue or ("University of Washington" if kind in THESIS_TYPES else None),
                  [source], links, **extra)


def researchworks_records(raw, coverage):
    for collection, label in SETS.items():
        paths = sorted((raw / "researchworks" / collection).glob("*.xml"))
        if not paths:
            continue
        count = 0
        expected = None
        for path in paths:
            root = ET.parse(path)
            token = root.find(".//{*}resumptionToken")
            if token is not None and token.get("completeListSize"):
                expected = int(token.get("completeListSize"))
            for entry in root.findall(".//{*}record"):
                count += 1
                header = entry.find("{*}header")
                if header is None or header.get("status") == "deleted":
                    continue
                oid = header.findtext("{*}identifier")
                info = defaultdict(list)
                for field in entry.findall(".//{*}field"):
                    schema = field.get("mdschema")
                    qualifier = field.get("qualifier")
                    if schema != "dc":
                        continue
                    key = field.get("element")
                    if qualifier:
                        key += "." + qualifier
                    if field.text:
                        info[key].append(clean(field.text))
                url = ENDPOINT + "?" + urlencode({"verb": "GetRecord",
                                                  "metadataPrefix": "dim", "identifier": oid})
                source = evidence("researchworks", url, "institutional-repository", collection=label)
                row = repository_record(info, oid.rsplit(":", 1)[-1], source,
                                        undergraduate=collection == "col_1773_36939")
                if row:
                    yield row
        coverage[collection] = {
            "source": "researchworks", "collection": label, "pages": len(paths),
            "retrieved": count, "reported": expected,
            "complete": not bool(token is not None and token.text),
        }


def researchworks_subjects(raw, coverage):
    root = raw / "researchworks-subjects"
    for subject in SUBJECTS:
        first = subject_snapshot(root, subject, 0)
        if not first.exists():
            continue
        header = search_result(first.read_bytes())["page"]
        total = header["totalElements"]
        seen = set()
        pages = 0
        for number in range(max(1, header["totalPages"])):
            path = subject_snapshot(root, subject, number)
            if not path.exists():
                break
            results = search_result(path.read_bytes())
            page = results["page"]
            if page["number"] != number or page["totalElements"] != total:
                raise ValueError(f"{path}: inconsistent repository pagination")
            pages += 1
            for result in results.get("_embedded", {}).get("objects", []):
                item = result["_embedded"]["indexableObject"]
                handle = item["handle"]
                if handle in seen:
                    continue
                seen.add(handle)
                info = defaultdict(list, {
                    name.removeprefix("dc."): [clean(entry["value"]) for entry in values]
                    for name, values in item["metadata"].items() if name.startswith("dc.")
                })
                info["title"] = info["title"] or [item["name"]]
                url = f"https://digital.lib.washington.edu/researchworks/items/{item['uuid']}"
                source = evidence("researchworks-subject", url, "repository-subject", subject=subject)
                row = repository_record(info, handle, source, [f"https://hdl.handle.net/{handle}"],
                                        fallback_type="other")
                if row:
                    yield row
        coverage["researchworks-subject-" + subject_slug(subject)] = {
            "source": "researchworks-subject", "subject": subject, "query": subject_url(subject),
            "pages": pages, "retrieved": len(seen), "reported": total,
            "complete": len(seen) == total,
        }


def work_keys(item):
    yield "record:" + item["id"]
    for url in item["links"]:
        if (key := identify(url)) and not key.startswith("arxiv:"):
            yield key
    # A dissertation and its journal spin-offs remain independent records.
    # Exact thesis titles identify a degree work even when the index uses its deposit year.
    if item["type"] == "book" and item["year"] and item["authors"]:
        title = normalized(item["title"])
        if len(title) >= 20:
            for author in item["authors"]:
                surname = author.split(",", 1)[0] if "," in author else author.split()[-1]
                yield f"book:{item['year']}:{normalized(surname)}:{title}"
    if item["type"] in THESIS_TYPES and len(item["authors"]) == 1:
        author = item["authors"][0]
        surname = author.split(",", 1)[0] if "," in author else author.split()[-1]
        title = normalized(item["title"])
        if len(title) >= 22:
            yield f"thesis:{normalized(surname)}:{title}"
        if item["type"] == "doctoral-dissertation" and item["year"] and any(
            e.get("program") == "Mathematics" or e.get("collection") == SETS["col_1773_4939"]
            for e in item["evidence"]
        ):
            names = [author, *(source["name_as_listed"] for source in item["evidence"]
                               if source["basis"] == "degree-roster"
                               and source.get("program") == "Mathematics"
                               and source.get("name_as_listed"))]
            for name in names:
                if "," in name:
                    last, first = name.split(",", 1)
                    name = first + " " + last
                yield f"math-doctorate:{item['year']}:{normalized(name)}"


def merge_into(existing, incoming):
    # A curated correction may identify a degree-roster citation as a report.
    # Keep the audited citation in its evidence without restoring thesis metadata.
    if (existing["id"] == incoming["id"] and existing["type"] == "report"
            and incoming["type"] in THESIS_TYPES
            and any(source["basis"] == "degree-roster-misattributed-report"
                    for source in existing["evidence"])):
        return
    if (existing["type"] in THESIS_TYPES and incoming["type"] in THESIS_TYPES
            and normalized(existing["title"]) != normalized(incoming["title"])):
        variants = existing.setdefault("alternate_titles", [])
        if incoming["title"] not in variants:
            variants.append(incoming["title"])
    for key in ("links", "evidence", "related_works"):
        for value in incoming.get(key, ()):
            values = existing.setdefault(key, [])
            if value not in values:
                values.append(value)
    excluded_fields = {
        field for source in existing["evidence"]
        if source["basis"] == "misattributed-indexed-citation-fields"
        for field in source["indexed_fields"]
    }
    for key, value in incoming.items():
        if key not in excluded_fields and not existing.get(key):
            existing[key] = value
    # An indexed alternate location may belong to a separately cataloged work.
    if existing.get("related_works"):
        related_urls = {relation["url"] for relation in existing["related_works"]}
        existing["links"] = [url for url in existing["links"] if url not in related_urls]


def separate_thesis_locations(item, lookup, items):
    """Keep indexed copies of a thesis separate from a DOI-identified work."""
    if item["type"] in THESIS_TYPES or not item["links"]:
        return
    primary = identify(item["links"][0])
    if not primary or not primary.startswith("doi:"):
        return

    work_links = []
    related = []
    for url in item["links"]:
        identifier = identify(url)
        match = lookup.get(identifier)
        if (identifier and identifier.startswith(("handle:", "researchworks-item:"))
                and match and match != item["id"] and items[match]["type"] in THESIS_TYPES):
            related.append({"id": match, "url": url, "basis": "indexed-repository-location"})
        else:
            work_links.append(url)
    if related:
        item["links"] = work_links
        item["related_works"] = related


def combine(iterables):
    items = {}
    lookup = {}
    for group in iterables:
        for row in group:
            # A curated record can identify links that the index attached to the wrong work.
            if previous := items.get(row["id"]):
                excluded = set(previous.get("misattributed_links", ()))
                if excluded:
                    row["links"] = [url for url in row["links"] if url not in excluded]
            separate_thesis_locations(row, lookup, items)
            keys = set(work_keys(row))
            matches = {lookup[k] for k in keys if k in lookup}
            if len(matches) > 1:
                # Ambiguous metadata should not merge separate already-cataloged works.
                if row["id"] in items:
                    merge_into(items[row["id"]], row)
                else:
                    items[row["id"]] = row
                continue
            if matches:
                identifier = next(iter(matches))
                left = {k for k in work_keys(items[identifier]) if k.startswith("doi:")}
                right = {k for k in keys if k.startswith("doi:")}
                if left and right and left.isdisjoint(right):
                    items[row["id"]] = row
                    continue
                merge_into(items[identifier], row)
            else:
                identifier = row["id"]
                items[identifier] = row
            lookup.update({k: identifier for k in keys})
    return items.values()



def write_book_index(output, batches):
    kinds = {"book", "lecture-notes"}
    with (output / "books.md").open("w", encoding="utf-8") as stream:
        stream.write("# Books, textbooks, and lecture notes\n\n")
        stream.write("The [catalog records](records/) contain additional sources and links. "
                     "Index classifications can include mathematical works from adjacent fields.\n")
        for shard, batch in sorted(batches.items()):
            entries = [item for item in batch if item["type"] in kinds]
            if not entries:
                continue
            stream.write(f"\n## {shard.capitalize()}\n\n")
            for row in sorted(entries, key=lambda item: (item["year"] or 0, item["title"].casefold())):
                title = row["title"].replace("[", "\\[").replace("]", "\\]")
                preferred = row["links"][0] if row["links"] else None
                title = f"[{title}](<{preferred}>)" if preferred else f"**{title}**"
                credits = ", ".join(row["authors"]) or "Author unrecorded"
                if row["authors"] and (role := row.get("contributor_role")):
                    credits = f"{credits}, {role}"
                location = row["venue"] or row.get("publisher")
                year = str(row["year"]) if row["year"] else "undated"
                reference = f" {location.rstrip('.')}." if location else ""
                stream.write(f"- {credits} ({year}). {title}.{reference}\n")

def check_coverage(output, coverage, allow_partial):
    manifest = output / "coverage.json"
    published = json.loads(manifest.read_text())["sources"] if manifest.exists() else {}
    missing = sorted(published.keys() - coverage.keys())
    if missing:
        raise SystemExit("Missing sources from the published catalog: " + ", ".join(missing))
    incomplete = sorted(name for name, entry in coverage.items() if entry.get("complete") is False)
    if incomplete and not allow_partial:
        raise SystemExit("Incomplete source snapshots: " + ", ".join(incomplete))
    for name in incomplete:
        previous = published.get(name, {})
        if previous.get("complete") or coverage[name].get("retrieved", 0) < previous.get("retrieved", 0):
            raise SystemExit(f"{name}: partial snapshots cannot replace broader published coverage")
    for name, entry in published.items():
        prior_years = {year for year, data in entry.get("by_year", {}).items() if data.get("available")}
        current_years = {year for year, data in coverage[name].get("by_year", {}).items()
                         if data.get("available")}
        if prior_years - current_years:
            raise SystemExit(f"{name}: missing source files for " + ", ".join(sorted(prior_years - current_years)))
    return incomplete


def write_records(output, items, coverage, captured, *, allow_partial=False):
    partial = check_coverage(output, coverage, allow_partial)
    records_dir = output / "records"
    records_dir.mkdir(parents=True, exist_ok=True)
    batches = defaultdict(list)
    for item in items:
        year = item["year"]
        shard = f"{year // 10 * 10}s" if year else "undated"
        batches[shard].append(item)
    all_types = Counter()
    all_sources = Counter()
    sources = Counter()
    links = Counter()
    files = {}
    for shard, batch in sorted(batches.items()):
        path = records_dir / f"{shard}.jsonl"
        files[path.name] = len(batch)
        with path.open("w", encoding="utf-8") as stream:
            for item in sorted(batch, key=lambda r: (r["year"] or 0, r["title"].casefold(), r["id"])):
                all_types[item["type"]] += 1
                sources.update({entry["source"] for entry in item["evidence"]})
                all_sources.update({entry["basis"] for entry in item["evidence"]})
                links["work_url" if item["links"] else
                      "venue_only" if item["venue"] else "citation_only"] += 1
                stream.write(json.dumps(item, ensure_ascii=False, separators=(",", ":")) + "\n")
    manifest_path = output / "coverage.json"
    if manifest_path.exists():
        prior = json.loads(manifest_path.read_text())
        for name in prior["files"].keys() - files.keys():
            if name == Path(name).name and name.endswith(".jsonl"):
                (records_dir / name).unlink(missing_ok=True)
    write_book_index(output, batches)
    meta = {
        "snapshot_date": captured, "records": sum(files.values()), "files": files,
        "link_coverage": dict(links), "records_by_type": dict(all_types),
        "records_by_source": dict(sources), "records_by_evidence": dict(all_sources),
        "sources": coverage, "partial_sources": partial,
    }
    manifest_path.write_text(json.dumps(meta, ensure_ascii=False,
                                                     sort_keys=True, indent=2) + "\n")
    print(json.dumps({k: v for k, v in meta.items() if k != "sources"}, ensure_ascii=False))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("raw", type=Path)
    parser.add_argument("--output", type=Path, default=CATALOG)
    parser.add_argument("--date", default=date.today().isoformat())
    parser.add_argument("--allow-partial", action="store_true",
                        help="Add explicitly marked source slices while preserving published coverage")
    args = parser.parse_args()
    coverage = {}
    curated = [json.loads(line) for line in (CATALOG / "curated.jsonl").read_text().splitlines() if line]
    items = combine((curated, researchworks_records(args.raw, coverage),
                     department_records(args.raw, coverage), mathematics_degrees(args.raw, coverage),
                     researchworks_subjects(args.raw, coverage), openalex_records(args.raw, coverage)))
    write_records(args.output, items, coverage, args.date, allow_partial=args.allow_partial)


if __name__ == "__main__":
    main()
