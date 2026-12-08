"""Extract thesis titles from UW graduation announcements and newsletters."""

import re

from bs4 import BeautifulSoup

from records import clean, evidence, record, stable_id

THESIS_PATTERN = re.compile(
    r"(?m)^([A-ZÀ-Ü][^\n]{2,90}?)\.\s+(?:His|Her|Their)\s+advisors?\s+(?:was|were)\s+"
    r"(.{2,150}?),?\s+and\s+(?:his|her|their)\s+thesis\s+title\s+was\s+[“\"]([^”\"]+)[”\"]",
    re.I | re.S,
)
DOCTORATE = re.compile(r"^Doctorate:?$", re.I)
NEXT_DEGREE = re.compile(r"^(?:Master|Bachelor)[’']s\s*:?$", re.I)
AUTHOR_ADVISORS = re.compile(r"^([^()|]+?)\s*\((.+)\)\s*(?:\|.*)?$")


def dissertation(author, advisor, title, year, url, source):
    title = clean(title).strip(".,“”\"")
    author = clean(author)
    advisor = re.sub(r"\s*\([^()]*@[^()]*\)", "", advisor)
    advisors = [clean(name) for name in re.split(r"\s+(?:&|and)\s+", advisor) if clean(name)]
    return record(stable_id(source, author, title), title, [author], year,
                  "doctoral-dissertation", "University of Washington",
                  [evidence(source, url, "degree-roster", program="Mathematics")],
                  advisors=advisors)


def from_announcement(path, year, url):
    soup = BeautifulSoup(path.read_bytes(), "html.parser")
    heading = soup.find(["h2", "h3", "h4"], string=DOCTORATE)
    if not heading:
        return
    section = heading.parent
    for block in section.find_all(["p", "div", "h2", "h3", "h4", "br"]):
        block.insert_before("\n")
        block.insert_after("\n")
    lines = [clean(line) for line in section.get_text().splitlines() if clean(line)]
    start = next(i for i, line in enumerate(lines) if DOCTORATE.fullmatch(line))
    end = next((i for i in range(start + 1, len(lines)) if NEXT_DEGREE.fullmatch(lines[i])), len(lines))
    for author_line, title_line in zip(lines[start + 1:end:2], lines[start + 2:end:2]):
        match = AUTHOR_ADVISORS.fullmatch(author_line.split("|", 1)[0].strip())
        if match:
            author, advisor = match.groups()
            advisor = re.sub(r"^advisors?:\s*", "", advisor, flags=re.I)
            title = re.sub(r"^Dissertation:\s*", "", title_line, flags=re.I).replace(r"\$", "$")
            if title:
                yield dissertation(author, advisor, title, year, url, "math-graduating-class")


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
