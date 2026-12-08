"""Download UW ResearchWorks OAI-PMH DIM metadata without downloading any papers."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from urllib.parse import urlencode
import xml.etree.ElementTree as ET

from harvest_openalex import request_page

ENDPOINT = "https://digital.lib.washington.edu/server/oai/request"
DISCOVERY = "https://digital.lib.washington.edu/server/api/discover/search/objects"
SUBJECTS = (
    "Algebra", "Algebraic geometry", "Algebraic topology", "Analysis", "Applied mathematics",
    "Biostatistics", "Combinatorics", "Computational mathematics", "Control theory", "Cryptography",
    "Differential equations", "Differential geometry", "Discrete mathematics", "Dynamical systems",
    "Econometrics", "Functional analysis", "Geometry", "Graph theory", "Group theory",
    "Mathematical biology", "Mathematical logic", "Mathematical modeling", "Mathematical physics",
    "Mathematics", "Mathematics education", "Number theory", "Numerical analysis",
    "Operations research", "Optimization", "Partial differential equations", "Probability",
    "Probability theory", "Quantitative ecology", "Representation theory", "Scientific computing",
    "Statistics", "Stochastic processes", "Theoretical Computer Science", "Topology",
)
SETS = {
    "col_1773_4939": "Mathematics dissertations and theses",
    "col_1773_4891": "Applied Mathematics dissertations and theses",
    "col_1773_4971": "Statistics dissertations and theses",
    "col_1773_4900": "Biostatistics dissertations and theses",
    "col_1773_4961": "Quantitative Ecology and Resource Management dissertations and theses",
    "col_1773_2129": "Mathematics e-prints",
    "col_1773_1977": "Applied Mathematics e-prints",
    "col_1773_53060": "Department of Mathematics collection",
    "col_1773_36939": "Department of Mathematics undergraduate honors theses",
    "col_1773_11641": "Statistics faculty papers",
    "col_1773_11640": "Biostatistics faculty papers",
    "col_1773_11645": "Information Systems and Operations Management collection",
}


def subject_slug(subject):
    return subject.lower().replace(" ", "-")


def subject_url(subject, page=0):
    return DISCOVERY + "?" + urlencode({"f.subject": subject + ",equals", "page": page, "size": 100})


def subject_snapshot(out, subject, page):
    slug = subject_slug(subject)
    suffix = f"-page-{page:02d}" if page else ""
    return out / f"{slug}{suffix}.json"


def search_result(data):
    return json.loads(data)["_embedded"]["searchResult"]


def harvest_subject(out, subject):
    out.mkdir(parents=True, exist_ok=True)
    number = 0
    while True:
        path = subject_snapshot(out, subject, number)
        raw = path.read_bytes() if path.exists() else request_page(subject_url(subject, number))
        page = search_result(raw)["page"]
        if page["number"] != number:
            raise RuntimeError(f"{subject}: expected page {number}, got {page['number']}")
        if not path.exists():
            pending = path.with_suffix(".tmp")
            pending.write_bytes(raw)
            pending.replace(path)
        number += 1
        if number >= page["totalPages"]:
            print(f"{subject}: {page['totalElements']} matches, {number} page(s)", flush=True)
            return


def harvest(out, collection):
    out = out / collection
    out.mkdir(parents=True, exist_ok=True)
    parameters = {"verb": "ListRecords", "metadataPrefix": "dim", "set": collection}
    pages = sorted(out.glob("page-*.xml"))
    if pages:
        token = ET.parse(pages[-1]).findtext(".//{*}resumptionToken")
        if not token:
            return
        parameters = {"verb": "ListRecords", "resumptionToken": token}
    number = len(pages) + 1
    while True:
        raw = request_page(ENDPOINT + "?" + urlencode(parameters))
        response = ET.fromstring(raw)
        error = response.find("{*}error")
        if error is not None and error.get("code") != "noRecordsMatch":
            raise RuntimeError(f"{collection}: {error.get('code')}: {error.text}")
        current = out / f"page-{number:04d}.xml"
        pending = current.with_suffix(".tmp")
        pending.write_bytes(raw)
        pending.replace(current)
        token = response.findtext(".//{*}resumptionToken")
        if not token:
            print(f"{collection}: complete, {number} page(s)", flush=True)
            return
        parameters = {"verb": "ListRecords", "resumptionToken": token}
        number += 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--subjects", action="store_true", help="Harvest repository subject facets")
    args = parser.parse_args()
    with ThreadPoolExecutor(max_workers=3) as pool:
        action, labels = (harvest_subject, SUBJECTS) if args.subjects else (harvest, SETS)
        list(pool.map(lambda name: action(args.output, name), labels))
