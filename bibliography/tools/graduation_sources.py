"""Extract thesis titles from UW graduation announcements and newsletters."""

import re

from bs4 import BeautifulSoup, NavigableString

from records import clean, evidence, record, stable_id

THESIS_PATTERN = re.compile(
    r"(?m)^([A-ZÀ-Ü][^\n]{2,90}?)\.\s+(?:His|Her|Their)\s+advisors?\s+(?:was|were)\s+"
    r"(.{2,150}?),?\s+and\s+(?:his|her|their)\s+thesis\s+title\s+was\s+[“\"]([^”\"]+)[”\"]",
    re.I | re.S,
)


def dissertation(author, advisor, title, year, url, source):
    title = clean(title).strip(".,“”\"")
    author = clean(author)
    return record(stable_id(source, author, title), title, [author], year,
                  "doctoral-dissertation", "University of Washington",
                  [evidence(source, url, "degree-roster", program="Mathematics")],
                  advisors=[clean(advisor)] if advisor else [])


def from_announcement(path, year, url):
    soup = BeautifulSoup(path.read_bytes(), "html.parser")
    for tag in soup.find_all(string=lambda v: v and re.match(r"^\s*Dissertation:", v)):
        if not isinstance(tag, NavigableString):
            continue
        line = tag.find_parent(["p", "div"])
        if line is None:
            continue
        previous = line.find_previous_sibling()
        while previous and not clean(previous.get_text(" ", strip=True)):
            previous = previous.find_previous_sibling()
        author_line = clean(previous.get_text(" ", strip=True)) if previous else ""
        author = re.match(r"([^()|]+?)\s*\(\s*advisor[s]?:\s*([^)]+)\)", author_line, re.I)
        title = clean(line.get_text(" ", strip=True)).removeprefix("Dissertation:").strip()
        if author and title:
            yield dissertation(*author.groups(), title, year, url, "math-graduating-class")


def from_newsletter(path, year, url):
    # Only consume blocks marked as completed doctorates and with quoted titles.
    for number, page in enumerate(path.read_text().split("\f"), 1):
        starter = re.search(r"The following students completed their doctorates", page, re.I)
        if not starter:
            continue
        text = page[starter.end():]
        scope = re.split(r"Below is a list|Master.s degree in Mathematics|Bachelor.s Degrees|"
                         r"Mathematics Undergraduate Endowed Scholarship", text)[0]
        scope = re.sub(r"(?<=[a-z]{3})[-­]\n(?=[a-z])", "", scope)
        for author, advisor, title in THESIS_PATTERN.findall(scope):
            author = re.sub(r"\s*\(see also below\)$", "", clean(author), flags=re.I)
            yield dissertation(author, advisor, title, year, f"{url}#page={number}", "math-newsletter")


def mathematics_degrees(raw, coverage):
    for folder, source, extension, extractor in (
        ("uw-math-graduating-classes", "math-graduating-class", ".html", from_announcement),
        ("uw-math-newsletters", "math-newsletter", ".raw.txt", from_newsletter),
    ):
        root = raw / folder
        manifest = root / "urls.tsv"
        if not manifest.exists():
            continue
        pages = {}
        for line in manifest.read_text().splitlines():
            year, url = line.split("\t", 1)
            path = root / (year + extension)
            if not path.exists():
                pages[year] = {"url": url, "available": False}
                continue
            records = list(extractor(path, int(year), url))
            pages[year] = {"url": url, "available": True, "extracted": len(records)}
            yield from records
        coverage[source] = {"source": source, "by_year": pages}
