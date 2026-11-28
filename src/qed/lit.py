"""`qed lit`: lightweight arXiv lookup (metadata, abstracts, LaTeX source excerpts)."""

from __future__ import annotations

import gzip
import io
import json
import re
import tarfile
import urllib.parse
import xml.etree.ElementTree as ET

API = "https://export.arxiv.org/api/query?"
NS = {"a": "http://www.w3.org/2005/Atom"}


from .net import fetch as _fetch  # noqa: E402


def _entries(xml: bytes) -> list[dict]:
    out = []
    for e in ET.fromstring(xml).findall("a:entry", NS):
        url = (e.findtext("a:id", "", NS) or "").strip()
        if "arxiv.org/abs/" not in url:
            continue
        out.append({"id": url.rsplit("/abs/", 1)[-1], "title": " ".join((e.findtext("a:title", "", NS) or "").split()),
                    "authors": [a.findtext("a:name", "", NS) for a in e.findall("a:author", NS)],
                    "published": (e.findtext("a:published", "", NS) or "")[:10],
                    "categories": [c.get("term") for c in e.findall("a:category", NS)],
                    "abstract": " ".join((e.findtext("a:summary", "", NS) or "").split()), "url": url})
    return out


def search(words: list[str], limit: int) -> list[dict]:
    q = " AND ".join(f'all:"{w}"' if " " in w else f"all:{w}" for w in words)
    return _entries(_fetch(API + urllib.parse.urlencode({"search_query": q, "max_results": limit, "sortBy": "relevance"})))


def by_id(arxiv_id: str) -> list[dict]:
    return _entries(_fetch(API + urllib.parse.urlencode({"id_list": arxiv_id})))


def source(arxiv_id: str) -> dict[str, str]:
    """Return {filename: text} for the TeX files of a paper's e-print."""
    blob = _fetch(f"https://arxiv.org/e-print/{arxiv_id}", timeout=120)
    files: dict[str, str] = {}
    try:
        with tarfile.open(fileobj=io.BytesIO(blob)) as tf:
            for m in tf.getmembers():
                if m.isfile() and m.name.lower().endswith((".tex", ".bbl")) and m.size < 5_000_000:
                    files[m.name] = tf.extractfile(m).read().decode("utf-8", "replace")
    except tarfile.ReadError:
        try:
            files["main.tex"] = gzip.decompress(blob).decode("utf-8", "replace")
        except OSError:
            if blob[:5] == b"%PDF-":
                raise RuntimeError("this paper has no TeX source on arXiv (PDF only)")
            files["main.tex"] = blob.decode("utf-8", "replace")
    return files


def grep(files: dict[str, str], pattern: str, context: int = 3, max_hits: int = 20) -> list[dict]:
    rx = re.compile(pattern, re.I)
    hits = []
    for name, text in files.items():
        lines = text.split("\n")
        last = -1
        for i, line in enumerate(lines):
            if rx.search(line) and i > last:
                lo, hi = max(0, i - context), min(len(lines), i + context + 1)
                hits.append({"file": name, "line": i + 1, "excerpt": "\n".join(lines[lo:hi])})
                last = hi
                if len(hits) >= max_hits:
                    return hits
    return hits


def cmd_lit(args) -> int:
    try:
        if args.arxiv_id and args.source:
            files = source(args.arxiv_id)
            out = {"ok": True, "id": args.arxiv_id, "files": {k: len(v) for k, v in files.items()}}
            if args.grep:
                out["hits"] = grep(files, args.grep)
        elif args.arxiv_id:
            res = by_id(args.arxiv_id)
            out = {"ok": bool(res), "results": res}
        elif args.query:
            res = search(args.query, args.limit)
            out = {"ok": True, "results": res}
        else:
            print("qed lit: give keywords or --id ARXIV_ID [--source --grep REGEX]")
            return 2
    except Exception as e:  # network failures are reported, not raised
        out = {"ok": False, "error": f"{type(e).__name__}: {e}"}
    if args.json:
        print(json.dumps(out, indent=2, ensure_ascii=False))
    elif not out["ok"]:
        print("lit: " + out.get("error", "no result"))
    elif "files" in out:
        print(f"arXiv:{out['id']} source files: " + ", ".join(f"{k} ({v} chars)" for k, v in out["files"].items()))
        for h in out.get("hits", []):
            print(f"--- {h['file']}:{h['line']}\n{h['excerpt']}")
    else:
        for r in out["results"]:
            print(f"[{r['id']}] {r['title']}\n    {', '.join(r['authors'][:6])} — {r['published']} — {' '.join(r['categories'][:3])}")
            print("    " + (r["abstract"] if args.arxiv_id else r["abstract"][:300] + ("…" if len(r["abstract"]) > 300 else "")))
        if not out["results"]:
            print("no results")
    return 0 if out["ok"] else 1
