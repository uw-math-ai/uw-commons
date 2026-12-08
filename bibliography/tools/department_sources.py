"""Extract citation fields from UW departmental publication and archive pages."""

import argparse
from pathlib import Path
import re
import ssl
from urllib.parse import urljoin, urlparse, urlunparse
from urllib.request import urlopen

from bs4 import BeautifulSoup, NavigableString

from records import clean, evidence, record, stable_id, valid_url

PAGES = {
    "applied-dissertations": "https://amath.washington.edu/phd-dissertations",
    "stat-theses": "https://stat.uw.edu/academics/theses",
    "stat-faculty-books": "https://stat.uw.edu/research/faculty-books",
    "reu": "https://sites.math.washington.edu/~reu/db/year.php",
    "stat-reports": "https://sites.stat.washington.edu/NRCSE/research/reports.html",
    "amath-books": "https://amath.washington.edu/research/faculty-books",
    "math-publications": "https://math.washington.edu/research/publications",
    "math-ai": "https://ai.math.uw.edu/research/",
    "rtr": "https://sites.math.washington.edu/~rtr/papers.html",
    "lee-publications": "https://sites.math.washington.edu/~lee/Research/papers.html",
}
AGE = r"(?:18|19|20)\d{2}"


def year_of(text):
    if match := re.search(rf"\b{AGE}\b", text):
        return int(match[0])
    return None


def people(text):
    parts = [clean(p).removeprefix("and ").strip(",") for p in re.split(r";|, | and | & ", text)]
    return [p for p in parts if p and p != "and"]


def citation_authors(text):
    names = re.sub(r"[, ]+et al\.?$", "", clean(text), flags=re.I).rstrip(".")
    if re.fullmatch(r"[^,;]+, [A-Z][^,;]+", names) and " and " not in names:
        return [names]
    return people(names)


def links_in(node, base):
    for link in node.select("a[href]"):
        target = link.get("href", "").strip()
        if target and not target.startswith(("#", "mailto:")):
            url = urljoin(base, target)
            if valid_url(url) and " " not in target:
                yield historical_url(url)


def historical_url(url):
    parts = urlparse(url)
    if parts.hostname == "www.math.washington.edu" and parts.path.startswith("/~"):
        return urlunparse(parts._replace(scheme="https", netloc="sites.math.washington.edu",
                                         path=re.sub(r"/{2,}", "/", parts.path)))
    return url


def listed_theses(soup, source, url, program):
    is_statistics = source == "stat-theses"
    for table in soup.select("table"):
        caption = table.find("caption")
        published = year_of(caption.get_text(" ", strip=True)) if caption else None
        for tr in table.select("tbody > tr"):
            cells = tr.find_all("td", recursive=False)
            if not cells:
                continue
            if heading := cells[0].find("h4"):
                published = year_of(heading.get_text(" ", strip=True))
                continue
            if len(cells) < 3 or not published:
                continue
            title, author = (cells[0], cells[1]) if is_statistics else (cells[1], cells[0])
            title_text = clean(title.get_text(" ", strip=True)).strip('"')
            name = clean(author.get_text(" ", strip=True))
            if not name or not title_text:
                continue
            advisor = clean(cells[2].get_text(" ", strip=True))
            # Department profile links are authorships, not dissertation locations.
            links = [u for u in links_in(title, url) if not urlparse(u).path.startswith("/people/")]
            yield record(stable_id(source, name, title_text), title_text, [name], published,
                         "doctoral-dissertation", "University of Washington", [
                             evidence(source, url, "degree-roster", program=program)
                         ], links, advisors=[advisor] if advisor else [])


def reu_papers(soup, url):
    for paragraph in soup.select("p"):
        author_tag = paragraph.find("b", recursive=False)
        if author_tag is None:
            continue
        participant = clean(author_tag.get_text(" ", strip=True))
        previous = []
        title = None
        links = []
        for node in [*paragraph.children, None]:
            if node is None or getattr(node, "name", None) in {"i", "br"}:
                if title and author_line:
                    yield record(stable_id("reu", title, *author_line), title, author_line, year,
                                 "undergraduate-thesis" if thesis else "report",
                                 "UW Mathematics REU Paper Archive",
                                 [evidence("reu", url, "uw-research-program")], links)
                title = None
                links = []
                if getattr(node, "name", None) == "i":
                    before = clean(" ".join(previous))
                    match = re.search(rf"(.+?)\s*\(({AGE})\)\s*$", before)
                    title = clean(node.get_text(" ", strip=True)).rstrip(".")
                    if not match or title.lower().startswith(("...", "…", "the method, implemented")):
                        title = None
                    else:
                        author_line = [clean(a) for a in match[1].split(";") if clean(a)]
                        if len(author_line) == 1 and ("," in author_line[0] and
                                                      participant.split()[-1] == author_line[0].split(",")[0]):
                            author_line = [participant]
                        year = int(match[2])
                        thesis = False
                previous = []
            elif title:
                if getattr(node, "name", None) == "a" and node.get("href"):
                    links.append(historical_url(urljoin(url, node["href"].strip())))
                if isinstance(node, NavigableString) and "thesis" in node.lower():
                    thesis = True
            else:
                previous.append(node.get_text(" ", strip=True) if hasattr(node, "get_text") else str(node))


def technical_reports(soup, url):
    for anchor in soup.select("td > a[href]"):
        heading = anchor.find_previous_sibling("b")
        authors = anchor.find_next_sibling("b")
        if not heading or not authors:
            continue
        number = re.search(r"TRS\s*number\s*(\d+)", heading.get_text(" ", strip=True), re.I)
        title = clean(anchor.get_text(" ", strip=True))
        if number and title:
            yield record(stable_id("nrcse", number[1], title), title,
                         people(authors.get_text(" ", strip=True)), None, "report",
                         "UW National Research Center for Statistics and the Environment",
                         [evidence("stat-reports", url, "uw-report-series")],
                         [urljoin(url, anchor["href"].strip())], report_number=number[1])


def applied_books(soup, url):
    for heading in soup.select("h2:has(a[href*='/research/publications/'])"):
        citation = clean(heading.get_text(" ", strip=True))
        match = re.fullmatch(rf"(.+?)\.?\s*\(({AGE})\)\.?\s+(.+?)[.,]\s+([^.,]+(?: Press| Basel)?)[.]?", citation)
        if not match:
            # Some years follow comma-separated author lists with periods in initials.
            match = re.match(rf"(.+?)\.?\s*\(({AGE})\)\.?\s+(.+)[.,]\s+([^.,]+)[.]?$", citation)
        if not match:
            continue
        author, year, title, publisher = match.groups()
        if clean(title) == "Iterative Methods for Solving Linear Systems":
            # Publisher's imprint corrects the department page's 1987 typo.
            year = "1997"
        links = list(links_in(heading, url))
        if clean(title) == "Iterative Methods for Solving Linear Systems":
            links.insert(0, "https://doi.org/10.1137/1.9781611970937")
        yield record(stable_id("amath-books", clean(title)), title, people(author), int(year), "book",
                     publisher, [evidence("amath-books", url, "faculty-publication-list")], links)



def statistics_books(soup, url):
    for heading in soup.select("h3:has(a[href^='/node/'])"):
        title_link = heading.find("a")
        title = clean(title_link.get_text(" ", strip=True))
        parent = heading.parent
        metadata = parent.find_all("em", recursive=False)
        authors = []
        for tag in metadata:
            authors.extend(people(clean(tag.get_text(" ", strip=True)).removeprefix("Author(s):").strip()))
        publication = next((p.get_text(" ", strip=True) for p in parent.select("p")
                            if "Published:" in p.get_text()), "")
        links = list(links_in(parent, url))
        locations = [u for u in links if urlparse(u).hostname != "stat.uw.edu"]
        yield record(stable_id("stat-books", title_link["href"]), title, authors,
                     year_of(publication), "book", None,
                     [evidence("stat-faculty-books", url, "faculty-publication-list")],
                     [*locations, urljoin(url, title_link["href"])])

def math_publications(soup, url, raw_dir):
    for number, tr in enumerate(soup.select("tbody > tr")):
        link = tr.select_one("td.views-field-field-citation a[href]")
        if not link:
            continue
        raw = clean(link.get_text(" ", strip=True))
        category = tr.select_one("td.views-field-field-research-category")
        kind = "book" if category and "Books" in category.get_text() else "article"
        match = re.match(r'^(.+?)[.,]\s*["“](.+?)["”]\s*(.*)$', raw)
        if match:
            author, title, location = match.groups()
            authors = citation_authors(author)
        else:
            # The entry URL supplies a specific title when citation punctuation varies.
            path = raw_dir / f"math-publication-{number:02d}.html"
            if not path.exists():
                continue
            detail = BeautifulSoup(path.read_bytes(), "html.parser")
            headings = detail.select("h1")
            title = clean(headings[-1].get_text(" ", strip=True))
            if title.casefold() in raw.casefold():
                sample = re.search(re.escape(title), raw, re.I)
                prefix = raw[:sample.start()].rstrip(" .,")
                if prefix:
                    authors = citation_authors(prefix)
                else:
                    after = raw[sample.end():].lstrip("., ")
                    authors = people(after.split(",")[0]) if " and " in after.split(",")[0] else []
            else:
                authors = []
            location = None
        found = re.findall(r'https?://doi\.org/[^\s<>]+', raw)
        yield record(stable_id("math-publications", link["href"]), title.rstrip("."), authors,
                     year_of(location or raw), kind, location,
                     [evidence("math-publications", url, "faculty-publication-list")],
                     [*(u.rstrip(".,") for u in found), *links_in(tr.select_one("td"), url)],
                     citation=raw)


def lab_publications(soup, url):
    for heading in soup.select("h3"):
        section = heading.find_previous("h2")
        if not section or clean(section.get_text()) not in {"Publications", "Preprints"}:
            continue
        block = heading.parent
        title = clean(heading.get_text(" ", strip=True))
        if not title:
            continue
        authors = block.select_one(".publication-authors, .pub-authors, .authors, .people")
        venue_node = block.select_one(".venue")
        venue = clean(venue_node.get_text(" ", strip=True)) if venue_node else None
        urls = list(links_in(block, url))
        year = year_of(venue or "")
        if not year:
            for target in urls:
                if month := re.search(r"arxiv\.org/(?:abs|pdf)/(\d\d)\d\d\.", target):
                    year = 2000 + int(month[1])
                    break
        yield record(stable_id("math-ai", title), title,
                     people(authors.get_text(" ", strip=True)) if authors else [], year,
                     "preprint" if clean(section.get_text()) == "Preprints" else "article",
                     venue,
                     [evidence("math-ai", url, "uw-research-program")], urls)


def author_bibliography(soup, source, url, start, author, affiliation):
    is_rtr = source == "rtr"
    nodes = soup.select("li[value]") if is_rtr else soup.select("li")
    for n, node in enumerate(nodes):
        parts = [part for part in node.contents if getattr(part, "name", None) not in ("li", "ol")]
        entry = clean(" ".join(p.get_text(" ", strip=True) if hasattr(p, "get_text") else str(p)
                               for p in parts))
        if is_rtr:
            first_link = node.find("a", href=True, recursive=False)
            if first_link is None:
                continue
            title = clean(first_link.get_text(" ", strip=True))
            venue = entry.removeprefix(title).lstrip(" ,.;")
            if byline := re.search(r"\s*\(by (.+)\)\.?$", venue, re.I):
                authors = people(byline[1])
                venue = venue[:byline.start()].rstrip()
            else:
                authors = [author]
            links = [urljoin(url, first_link["href"])]
        else:
            # Take the original citation through the first journal name, before link labels.
            title_tag = node.find("a", href=True, recursive=False)
            if title_tag:
                title = clean(title_tag.get_text(" ", strip=True))
            elif parenthetical := re.match(r"(.+?)\s+\(with ", entry):
                title = parenthetical[1]
            else:
                journal = node.find("em")
                title = entry.split(clean(journal.get_text(" ", strip=True)), 1)[0].rstrip(" ,.") if journal else ""
            venue = entry.removeprefix(title).lstrip(" ,.;")
            authors = [author]
            if coauthors := re.match(r"\(with ([^)]+)\)[, ]*", venue):
                authors.extend(people(coauthors[1]))
                venue = venue[coauthors.end():]
            venue = re.split(r" (?:Published|ArXiv) (?:Article|Preprint|Monograph|article|preprint)", venue)[0]
            links = list(links_in(node, url))
        year = year_of(venue)
        if year is None or year < start or not title:
            continue
        kind = "preprint" if "submitted" in venue.lower() else "article"
        yield record(stable_id(source, node.get("value") or n, title), title, authors, year, kind,
                     venue, [evidence(source, url, "author-bibliography",
                                      appointment_source=affiliation, first_year=start)], links)


def department_records(raw, coverage):
    for source, url in PAGES.items():
        path = raw / source
        if not path.exists():
            continue
        html = path.read_text(errors="replace")
        if source == "rtr":
            html = re.sub(r"<a\s*/>", "</a>", html, flags=re.I)
        soup = BeautifulSoup(html, "html.parser")
        match source:
            case "applied-dissertations" | "stat-theses":
                program = "Statistics" if source == "stat-theses" else "Applied Mathematics"
                records = listed_theses(soup, source, url, program)
            case "reu":
                records = reu_papers(soup, url)
            case "stat-reports":
                records = technical_reports(soup, url)
            case "amath-books":
                records = applied_books(soup, url)
            case "stat-faculty-books":
                records = statistics_books(soup, url)
            case "math-publications":
                records = math_publications(soup, url, raw)
            case "math-ai":
                records = lab_publications(soup, url)
            case "rtr":
                records = author_bibliography(soup, source, url, 1966, "R. T. Rockafellar",
                                              "https://sites.math.washington.edu/~rtr/vita.pdf")
            case "lee-publications":
                records = author_bibliography(soup, source, url, 1987, "John M. Lee",
                                              "https://sites.math.washington.edu/~lee/Research/cv.html")
        batch = list(records)
        coverage[source] = {"source": source, "url": url, "extracted": len(batch)}
        yield from batch


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--statistics-intermediate", type=Path,
                        help="InCommon intermediate PEM if the Statistics server omits it")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for source, url in PAGES.items():
        context = ssl.create_default_context()
        if source.startswith("stat-") and args.statistics_intermediate:
            context.load_verify_locations(cafile=args.statistics_intermediate)
        with urlopen(url, timeout=35, context=context) as response:
            data = response.read()
        (args.output / source).write_bytes(data)
        if source == "math-publications":
            soup = BeautifulSoup(data, "html.parser")
            for number, tr in enumerate(soup.select("tbody > tr")):
                if link := tr.select_one("td.views-field-field-citation a[href]"):
                    detail = urljoin(url, link["href"])
                    with urlopen(detail, timeout=35) as response:
                        (args.output / f"math-publication-{number:02d}.html").write_bytes(response.read())
