"""`qed search`: find real Mathlib declarations instead of guessing names.

  qed search sum range succ            keyword search over a local declaration index
  qed search --check Finset.sum_comm   ask Lean itself: does it exist, what is its exact type?
  qed search --loogle "_ * (_ + _)"    type-pattern search via loogle.lean-lang.org
"""

from __future__ import annotations

import json
import os
import re
import tempfile
import urllib.parse
from pathlib import Path

from . import paths
from .proc import default_rss_budget_mb, file_lock, lean_memory_mb, run

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|unsafe|partial)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|alias)\s+([^\s:({\[⦃]+)")
PACKAGES = ("mathlib", "batteries")


def _index_path(base: Path) -> Path:
    rev = "unknown"
    try:
        for p in json.loads((base / "lake-manifest.json").read_text())["packages"]:
            if p["name"] == "mathlib":
                rev = p["rev"][:12]
    except Exception:
        pass
    return paths.qed_home() / "cache" / f"decl-index-{rev}.jsonl"


def build_index(base: Path) -> Path:
    out = _index_path(base)
    out.parent.mkdir(parents=True, exist_ok=True)
    with file_lock(out.parent / ".index.lock"):
        tmp = out.with_suffix(".jsonl.tmp")
        n = 0
        with tmp.open("w") as fh:
            for pkg in PACKAGES:
                root = base / ".lake" / "packages" / pkg
                if not root.is_dir():
                    continue
                for f in sorted(root.rglob("*.lean")):
                    rel = f.relative_to(root)
                    if rel.parts[0] in (".lake", "test", "MathlibTest", "BatteriesTest", "scripts", "Archive", "Counterexamples", "docs", "Cache", "LongestPole", "DownstreamTest"):
                        continue
                    module = ".".join(rel.with_suffix("").parts)
                    ns: list[str] = []
                    try:
                        lines = f.read_text(errors="replace").split("\n")
                    except OSError:
                        continue
                    for i, line in enumerate(lines):
                        if line.startswith("namespace "):
                            ns.append(line.split()[1])
                            continue
                        if line.startswith("end ") and ns and line.split()[1:2] == [ns[-1]]:
                            ns.pop()
                            continue
                        if line[:1] in (" ", "\t", "-", "/", ""):
                            continue
                        m = DECL.match(line)
                        if not m or (m.group(2).startswith("_") and not m.group(2).startswith("_root_.")):
                            continue
                        name = m.group(2)
                        if name.startswith("_root_."):
                            full = name[7:]
                        else:
                            full = ".".join([*ns, name]) if ns else name
                        sig = line
                        j = i + 1
                        while ":=" not in sig and " where" not in sig and j < len(lines) and j < i + 8 and lines[j].strip():
                            sig += " " + lines[j].strip()
                            j += 1
                        sig = re.split(r":=|\bwhere\b|\s\|\s", sig)[0]
                        fh.write(json.dumps({"n": full, "k": m.group(1), "m": module, "l": i + 1,
                                             "s": " ".join(sig.split())[:400]}, ensure_ascii=False) + "\n")
                        n += 1
        os.replace(tmp, out)
    return out


def local_search(words: list[str], limit: int, reindex: bool = False) -> dict:
    base = paths.lean_base()
    if not (base / ".lake" / "packages" / "mathlib").is_dir():
        return {"ok": False, "error": "Mathlib sources not found; run `qed setup` first", "results": []}
    idx = _index_path(base)
    if reindex or not idx.exists():
        build_index(base)
    words_l = [w.lower() for w in words]
    scored = []
    with idx.open() as fh:
        for line in fh:
            low = line.lower()
            if not all(w in low for w in words_l):
                continue
            d = json.loads(line)
            name_l = d["n"].lower()
            hits = sum(w in name_l for w in words_l)
            score = hits * 10 - len(d["n"]) / 40 + (3 if d["k"] in ("theorem", "lemma") else 0)
            if name_l.split(".")[-1] in words_l or name_l == ".".join(words_l):
                score += 20
            scored.append((score, d))
    scored.sort(key=lambda x: -x[0])
    res = [{"name": d["n"], "kind": d["k"], "module": d["m"], "line": d["l"], "signature": d["s"]} for _, d in scored[:limit]]
    return {"ok": True, "total_matches": len(scored), "results": res,
            "note": "Names come from a source-text index (namespaces are approximated). Confirm with `qed search --check NAME`."}


def check_names(names: list[str], timeout: int = 600) -> dict:
    base = paths.lean_base()
    scope_file = base / ".qed-cache-scope"
    imports = scope_file.read_text().split() if scope_file.exists() else ["Mathlib"]
    body = "\n".join(f"import {m}" for m in imports) + """
set_option pp.fullNames true
open Lean Elab Command in
elab "#qed_module " n:ident : command => do
  let env ← getEnv
  if let some i := env.getModuleIdxFor? n.getId then
    logInfo m!"QED_MODULE {env.header.moduleNames[i.toNat]!}"
"""
    for n in names:
        body += f'#eval IO.println "QED_CHECK_BEGIN {n}"\n#check @{n}\n#qed_module {n}\n'
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(body)
    mem = lean_memory_mb()
    rss_cap = (mem + 1024) if mem else default_rss_budget_mb()
    r = run(["lake", "env", "lean", *(["-M", str(mem)] if mem else []), f.name], cwd=base, timeout=timeout, max_rss_mb=rss_cap)
    Path(f.name).unlink(missing_ok=True)
    results, cur, mode = [], None, "sig"
    for line in (r.out + "\n" + r.err).splitlines():
        if line.startswith("QED_CHECK_BEGIN "):
            cur = {"name": line.split(" ", 1)[1], "exists": False, "signature": "", "module": None, "notes": ""}
            results.append(cur)
            mode = "sig"
        elif cur is None:
            continue
        elif line.startswith("QED_MODULE "):
            cur["module"] = line.split(" ", 1)[1]
        elif re.search(r"\.lean:\d+:\d+: error(\([^)]*\))?:", line):
            cur["error"] = re.sub(r"^.*?error(\([^)]*\))?:\s*", "", line)
            mode = "err"
        elif re.search(r"\.lean:\d+:\d+: warning(\([^)]*\))?:", line):
            cur["notes"] += re.sub(r"^.*?warning(\([^)]*\))?:\s*", "", line) + "\n"
            mode = "note"
        elif line.startswith(("@" + cur["name"] + " :", cur["name"] + " :")):
            mode = "sig"
            cur["exists"] = True
            cur["signature"] = line + "\n"
        elif mode == "sig" and cur["exists"]:
            cur["signature"] += line + "\n"
        elif mode == "note":
            cur["notes"] += line + "\n"
    for c in results:
        c["signature"] = c["signature"].strip()
        c["notes"] = c["notes"].strip()
        c["exists"] = c["exists"] and "error" not in c
    partial = {}
    if "Mathlib" not in imports:
        partial = {"partial_scope": True, "note": f"Checked against partial Mathlib cache ({', '.join(imports)}); "
                   "run `qed cache get <Module>` to cache additional modules."}
    return {**partial, "ok": bool(results) or not names, "imports_checked_against": imports, "results": results,
            **({"raw": r.text[-1500:]} if not results else {})}


def loogle(query: str, limit: int) -> dict:
    url = "https://loogle.lean-lang.org/json?q=" + urllib.parse.quote(query)
    try:
        from .net import fetch
        data = json.loads(fetch(url, timeout=40))
    except Exception as e:  # network errors must not crash an agent loop
        return {"ok": False, "error": f"loogle request failed: {e}", "results": []}
    if "error" in data:
        return {"ok": False, "error": data["error"], "suggestions": data.get("suggestions", []), "results": []}
    hits = data.get("hits", [])
    return {"ok": True, "total_matches": data.get("count", len(hits)),
            "results": [{"name": h["name"], "module": h.get("module"), "signature": h.get("type", "")} for h in hits[:limit]]}


def cmd_search(args) -> int:
    if args.check:
        out = check_names(args.check)
    elif args.loogle:
        out = loogle(" ".join(args.query), args.limit)
    elif args.query or args.reindex:
        out = local_search(args.query, args.limit, args.reindex)
    else:
        print("qed search: give keywords, --check NAME, or --loogle QUERY")
        return 2
    if args.json:
        print(json.dumps(out, indent=2, ensure_ascii=False))
    else:
        if not out.get("ok"):
            print("search failed: " + str(out.get("error", out.get("raw", ""))))
            for s in out.get("suggestions", []):
                print("  did you mean: " + s)
        for r in out["results"]:
            if "exists" in r:
                if r["exists"]:
                    print(f"✓ {r['name']}   (import {r['module']})\n    {r['signature']}")
                    if r.get("notes"):
                        print("    note: " + r["notes"].splitlines()[0])
                else:
                    print(f"✗ {r['name']}   DOES NOT EXIST — {r.get('error', '')}")
            else:
                print(f"{r['name']}   (import {r['module']})\n    {r['signature']}")
        if out.get("total_matches", 0) > len(out["results"]):
            print(f"… {out['total_matches'] - len(out['results'])} more matches; refine the query or raise --limit")
        if out.get("note") and (not args.check or sum(r["exists"] for r in out["results"]) < len(args.check)):
            print("note: " + out["note"])
    if args.check:
        return 0 if out["results"] and all(r["exists"] for r in out["results"]) else 1
    return 0 if out.get("ok") and out["results"] else 1
