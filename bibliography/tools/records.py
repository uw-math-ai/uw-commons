"""Shared fields for catalog builders."""

import hashlib
import re
import unicodedata
from urllib.parse import unquote, urlparse


def clean(value):
    return " ".join(unicodedata.normalize("NFC", value or "").split())


def normalized(value):
    return re.sub(r"[\W_]+", "", unicodedata.normalize("NFKC", value).casefold())


def valid_url(value):
    try:
        url = urlparse(value or "")
        if (
            url.scheme in {"http", "https"}
            and url.hostname
            and "." in url.hostname
            and not url.username
            and not re.search(r"[\s<>]", value)
        ):
            return value
    except ValueError:
        pass
    return None


def stable_id(namespace, *values):
    material = "\x00".join(map(str, values)).encode("utf-8")
    return f"{namespace}:{hashlib.sha256(material).hexdigest()[:20]}"


def identify(url):
    """Return a stable external identifier for some common work URLs."""
    if not valid_url(url):
        return None
    parts = urlparse(url)
    path = unquote(parts.path).rstrip("/")
    host = parts.hostname.lower()
    if host in {"doi.org", "dx.doi.org"} and re.match(r"^/10\.\d+/", path):
        return "doi:" + path[1:].casefold()
    if host in {"link.springer.com", "www.nature.com", "onlinelibrary.wiley.com",
                "www.tandfonline.com", "epubs.siam.org", "www.worldscientific.com"}:
        if match := re.search(r"/(10\.\d+/.+)$", path):
            return "doi:" + match[1].casefold()
    if host in {"arxiv.org", "www.arxiv.org", "export.arxiv.org"}:
        if match := re.match(r"^/(?:abs|pdf)/(.+?)(?:v\d+)?(?:\.pdf)?$", path):
            return "arxiv:" + match[1].casefold()
    if host in {"hdl.handle.net", "digital.lib.washington.edu"}:
        if match := re.search(r"(?:^|/)1773/(\d+)(?:/|$)", path):
            return "handle:1773/" + match[1]
        if match := re.search(r"/items/([a-f0-9-]{36})(?:/|$)", path, re.I):
            return "researchworks-item:" + match[1].lower()
    return None


def evidence(source, url, basis, **details):
    return {"source": source, "url": url, "basis": basis, **details}


def record(identifier, title, authors, year, kind, venue, sources, links=(), **details):
    return {
        "id": identifier,
        "title": clean(title),
        "authors": list(dict.fromkeys(clean(a) for a in authors if clean(a))),
        "year": year,
        "type": kind,
        "venue": clean(venue) or None,
        "links": list(dict.fromkeys(u for u in links if valid_url(u))),
        "evidence": sources,
        **details,
    }
