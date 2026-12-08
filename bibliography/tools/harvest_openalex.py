"""Checkpoint a paginated OpenAlex query, retaining exact raw evidence locally."""

import argparse
import json
import os
from pathlib import Path
import time
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import Request, urlopen

ENDPOINT = "https://api.openalex.org/works"
UW = "authorships.institutions.lineage:I201448701"
FIELDS = (
    "id,doi,display_name,publication_year,type,primary_topic,topics,authorships,"
    "primary_location,best_oa_location,locations,biblio,ids,is_authors_truncated"
)


def request_page(url):
    for attempt in range(5):
        try:
            request = Request(url, headers={"User-Agent": "UW-Commons-bibliography/1.0"})
            with urlopen(request, timeout=90) as response:
                return response.read()
        except HTTPError as error:
            if error.code not in {429, 500, 502, 503, 504} or attempt == 4:
                raise RuntimeError(f"OpenAlex returned HTTP {error.code}: {error.read().decode()[:500]}") from error
            retry = error.headers.get("Retry-After", "")
            time.sleep(min(int(retry), 60) if retry.isdigit() else 2 ** attempt)
        except (URLError, TimeoutError):
            if attempt == 4:
                raise
            time.sleep(2 ** attempt)


def number_of_pages(response):
    return (response["meta"]["count"] + 199) // 200


def harvest(out, criteria, *, use_uw_filter=True):
    out.mkdir(parents=True, exist_ok=True)
    parameters = {
        "filter": f"{UW},{criteria}" if use_uw_filter else criteria,
        "per_page": 200,
        "sort": "publication_year:asc",
        "select": FIELDS,
    }
    query_url = ENDPOINT + "?" + urlencode(parameters)
    marker = out / "query.txt"
    if marker.exists() and marker.read_text().strip() != query_url:
        raise SystemExit(f"{out} already contains a different query.")
    marker.write_text(query_url + "\n")
    pages = sorted(out.glob("page-*.json"))
    if pages:
        last = json.loads(pages[-1].read_text())
        if number_of_pages(last) <= len(pages):
            print(f"{out.name}: pagination complete", flush=True)
            return
    for number in range(len(pages) + 1, 51):
        signed = {}
        if api_key := os.getenv("OPENALEX_API_KEY"):
            signed["api_key"] = api_key
        raw = request_page(query_url + "&" + urlencode({"page": number, **signed}))
        response = json.loads(raw)
        current = out / f"page-{number:05d}.json"
        pending = current.with_suffix(".tmp")
        pending.write_bytes(raw)
        pending.replace(current)
        if number == 1 or number % 10 == 0 or not response["results"]:
            print(f"{out.name}: page {number}; API count {response['meta']['count']}", flush=True)
        if number >= number_of_pages(response):
            break
    else:
        raise SystemExit(f"{out.name}: query exceeds 10,000 results; split its year range.")
    print(f"{out.name}: pagination complete", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("criteria", help="Filter clauses appended to UW's institutional lineage")
    parser.add_argument("--author-window", action="store_true",
                        help="Use explicit author IDs and documented dates instead of the UW affiliation filter")
    args = parser.parse_args()
    harvest(args.output, args.criteria, use_uw_filter=not args.author_window)
