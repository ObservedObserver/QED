"""`qed paper`: turn a verified workspace into an arXiv-style LaTeX manuscript and PDF.

The agent writes prose in paper/sections/*.tex. Everything that makes a claim of
*verification* is generated here from the audit report, never typed by hand:

  - \\leanref{Name} badges are only allowed for theorems that passed the audit
  - every theorem-like environment must be marked \\leanref{...} or \\unverified
  - the disclosure block, formalization map, axiom audit (with raw `#print axioms`
    output), dependency graph, refuted-conjecture table and Lean sources are generated
"""

from __future__ import annotations

import json
import re
import shutil
import time
from pathlib import Path

from . import paths
from .audit import STANDARD_AXIOMS, audit_project, load_lock, project_modules, write_reports
from .proc import run, which

THEOREM_ENVS = ("theorem", "lemma", "proposition", "corollary")
TODO = "TODO(qed)"


def tex_escape(s: str) -> str:
    rep = {"\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "$": r"\$", "#": r"\#", "_": r"\_",
           "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}"}
    return "".join(rep.get(c, c) for c in s)


def _verbatim(env: str, text: str) -> str:
    return f"\\begin{{{env}}}\n{text.rstrip()}\n\\end{{{env}}}\n"


def _workspace(args) -> Path | None:
    return Path(args.workspace).resolve() if args.workspace else paths.find_workspace()


# ----------------------------------------------------------------------------- init

def cmd_init_paper(ws: Path, out: Path, as_json: bool) -> int:
    sections = out / "sections"
    sections.mkdir(parents=True, exist_ok=True)
    lock = load_lock(ws / "lean")["targets"]
    ledger = json.loads((ws / "verified_ledger.json").read_text())["entries"] if (ws / "verified_ledger.json").exists() else []
    created = []

    def write(path: Path, text: str):
        if not path.exists():
            path.write_text(text)
            created.append(str(path.relative_to(ws)))

    write(out / "meta.json", json.dumps({
        "title": f"{TODO}: title", "authors": [f"{TODO}: author"], "date": time.strftime("%B %Y"),
        "include_lean_sources": True}, indent=2) + "\n")
    write(sections / "00-abstract.tex", f"% {TODO}: 4-8 sentence abstract. State the result and that it is Lean-verified.\n")
    write(sections / "10-introduction.tex",
          "\\section{Introduction}\n% " + TODO + ": problem, context, what is proved, where the difficulty lies.\n"
          "% The problem statement lives in ../problem.md.\n")
    write(sections / "20-preliminaries.tex", "\\section{Preliminaries}\n% " + TODO + ": notation and definitions, matching the Lean definitions.\n")
    body = ["\\section{Results}", f"% {TODO}: order the statements, write a rigorous natural-language proof for each.",
            "% Keep \\leanref{...} on statements that are formalized; mark anything else \\unverified.", ""]
    seen = set()
    for name in list(lock) + [e["theorem"] for e in ledger]:
        if name in seen:
            continue
        seen.add(name)
        env = "theorem" if name in lock else "lemma"
        body += [f"\\begin{{{env}}}\\leanref{{{name}}}", f"% {TODO}: state this in ordinary mathematical language.",
                 f"\\end{{{env}}}", f"\\leanstatement{{{name}}}", "\\begin{proof}", f"% {TODO}", "\\end{proof}", ""]
    write(sections / "30-results.tex", "\n".join(body))
    write(sections / "40-discussion.tex", "\\section{Discussion}\n% " + TODO + ": limits of the result, what was tried and failed (see ../record.md), open questions.\n")
    out_obj = {"ok": True, "paper_dir": str(out), "created": created}
    print(json.dumps(out_obj, indent=2) if as_json else
          f"paper scaffold in {out}\n  " + "\n  ".join(created or ["(nothing new; existing files kept)"])
          + f"\nfill in every `{TODO}` marker, then run `qed paper build`")
    return 0


# ----------------------------------------------------------------------------- generated pieces

def _disclosure(report: dict, n_verified: int, n_unverified: int) -> str:
    return "\n".join([
        "\\begin{shaded}\\small",
        "\\textbf{Disclosure.} This manuscript was produced with the assistance of AI coding agents running the QED harness. ",
        f"Statements carrying a {{\\sffamily\\footnotesize\\color{{qedgreen}}[Lean\\,$\\checkmark$]}} badge ({n_verified} in this paper) "
        f"were formalized and machine-checked in Lean~4 (\\texttt{{{tex_escape(report.get('lean_toolchain') or '?')}}}, "
        f"Mathlib \\texttt{{{tex_escape(report.get('mathlib') or 'n/a')}}}) with no \\texttt{{sorry}} and no axioms beyond "
        + ", ".join(f"\\texttt{{{tex_escape(a)}}}" for a in STANDARD_AXIOMS) + "; the audit is reproduced in Appendix~A. ",
        f"Statements marked {{\\sffamily\\footnotesize\\color{{qedgray}}[not formalized]}} ({n_unverified}) and \\emph{{all}} prose, "
        "including the natural-language proofs and the correspondence between informal and formal statements, are exposition "
        "that no machine has checked. This manuscript has not been peer reviewed.",
        "\\end{shaded}", ""])


def _audit_appendix(report: dict, names: list[str]) -> str:
    rows = "\n".join(f"\\texttt{{{tex_escape(c['id'])}}} & {'pass' if c['status'] == 'pass' else c['status']} & "
                     f"{tex_escape(c['summary'])} \\\\" for c in report["checks"])
    out = ["\\section{Formalization and axiom audit}",
           "This appendix is generated from the report of \\texttt{qed audit}; none of it is hand-written. "
           f"Verdict: \\textbf{{{report['verdict']}}} ({tex_escape(report['timestamp'])}).", "",
           "\\begin{center}\\small\\begin{tabular}{@{}llp{0.6\\linewidth}@{}}\\toprule",
           "Check & Result & Detail \\\\\\midrule", rows, "\\bottomrule\\end{tabular}\\end{center}", "",
           "\\noindent To reproduce: install the toolchain above, run \\texttt{lake exe cache get} and \\texttt{lake build} in the "
           "Lean project, then \\texttt{\\#print axioms} on each theorem below (or run \\texttt{qed audit}).", ""]
    by = {t["name"]: t for t in report["targets"]}
    for n in names:
        t = by[n]
        out += [f"\\subsection*{{\\texttt{{{tex_escape(n)}}}}}\\label{{lean:{n}}}",
                f"Module \\texttt{{{tex_escape(t['module'])}}}. "
                + (f"Statement locked before proving; fingerprint \\texttt{{{t['fingerprint'][7:23]}\\ldots}} matches the lock."
                   if t.get("locked_fingerprint") else f"Statement fingerprint \\texttt{{{t['fingerprint'][7:23]}\\ldots}}."),
                _verbatim("leancode", t["statement"]), "Raw output of \\texttt{\\#print axioms}:",
                _verbatim("rawoutput", t["raw_print_axioms"])]
    return "\n".join(out)


_AUX = re.compile(r"\.(match_\d+|proof_\d+|eq_\d+|eq_def|eq_unfold|_[^.]*|rec|casesOn|recOn|below|brecOn|noConfusion\w*|sizeOf_spec|injEq|inj)$")


def _dependency_graph(report: dict, names: list[str], max_nodes: int = 36) -> str:
    deps = report.get("dependencies", {})
    keep, todo = [], list(names)
    while todo and len(keep) < max_nodes:
        n = todo.pop(0)
        if n in keep or n not in deps:
            continue
        keep.append(n)
        todo += [u for u in deps[n]["uses"] if deps.get(u, {}).get("kind") in ("theorem", "def") and not _AUX.search(u)]
    if len(keep) < 2:
        return ""
    depth: dict = {}

    def d(n, stack=()):
        if n in depth:
            return depth[n]
        kids = [u for u in deps[n]["uses"] if u in keep and u not in stack]
        depth[n] = 1 + max((d(u, stack + (n,)) for u in kids), default=-1)
        return depth[n]

    for n in keep:
        d(n)
    top = max(depth.values())
    layers: dict = {}
    for n in keep:
        layers.setdefault(top - depth[n], []).append(n)
    lines = ["\\section{Dependency structure}",
             "Arrows point from a declaration to the project declarations its Lean proof (or statement) uses. "
             "Green nodes are main results, rectangles are theorems, rounded nodes are definitions. Mathlib dependencies are omitted.", "",
             "\\begin{center}\\resizebox{\\ifdim\\width>\\linewidth\\linewidth\\else\\width\\fi}{!}{%",
             "\\begin{tikzpicture}[>=Stealth, every node/.style={font=\\ttfamily\\footnotesize, inner sep=3pt},",
             "  thm/.style={draw=qedblue, thick}, main/.style={draw=qedgreen, very thick, fill=qedgreen!8},",
             "  dfn/.style={draw=qedgray, rounded corners=4pt}]"]
    ids = {n: f"n{i}" for i, n in enumerate(keep)}
    common = _common_prefix(keep)
    for layer, ns in sorted(layers.items()):
        width = 4.6
        for i, n in enumerate(ns):
            x = (i - (len(ns) - 1) / 2) * width
            style = "main" if n in names else ("dfn" if deps[n]["kind"] == "def" else "thm")
            lines.append(f"  \\node[{style}] ({ids[n]}) at ({x:.2f},{-1.5 * layer:.2f}) {{{tex_escape(n[len(common):])}}};")
    for n in keep:
        for u in deps[n]["uses"]:
            if u in ids:
                lines.append(f"  \\draw[->, qedgray] ({ids[n]}) -- ({ids[u]});")
    lines += ["\\end{tikzpicture}}\\end{center}", ""]
    if common:
        lines.insert(2, f"All names are relative to the namespace \\texttt{{{tex_escape(common.rstrip('.'))}}}.")
    return "\n".join(lines)


def _common_prefix(names: list[str]) -> str:
    parts = [n.split(".") for n in names]
    pre = []
    for comps in zip(*parts):
        if len(set(comps)) != 1:
            break
        pre.append(comps[0])
    pre = pre[:min(len(p) for p in parts) - 1]
    return ".".join(pre) + "." if pre else ""


def _falsify_appendix(ws: Path) -> str:
    logs = sorted((ws / "falsify").glob("*.json")) if (ws / "falsify").is_dir() else []
    rows = []
    for f in logs:
        r = json.loads(f.read_text())
        claim = r.get("claim") or (Path(r["script"]).name if r.get("script") else "")
        dom = "; ".join(r.get("domains") or [])
        cx = json.dumps(r["counterexamples"][0], ensure_ascii=False) if r.get("counterexamples") else "---"
        verdict = {"counterexample_found": "\\textcolor{qedred}{refuted}", "no_counterexample": "survived"}.get(r["verdict"], r["verdict"])
        rows.append(f"{tex_escape(r.get('label') or f.stem)} & \\texttt{{{tex_escape(claim[:90])}}} & {verdict} & "
                    f"\\texttt{{{tex_escape(cx[:70])}}} & {r.get('checked') if r.get('checked') is not None else '?'} \\\\"
                    + (f"\n & \\multicolumn{{4}}{{l}}{{\\footnotesize domain: \\texttt{{{tex_escape(dom[:110])}}}}} \\\\" if dom else ""))
    if not rows:
        return ""
    return "\n".join(["\\section{Numerical experiments}",
                      "Claims tested with \\texttt{qed falsify} during the research run. ``Survived'' means no counterexample was found in "
                      "the stated finite range; it is evidence, not proof.", "",
                      "{\\small\\begin{longtable}{@{}p{0.17\\linewidth}p{0.33\\linewidth}lp{0.2\\linewidth}r@{}}\\toprule",
                      "Label & Claim & Outcome & First counterexample & Cases \\\\\\midrule", *rows,
                      "\\bottomrule\\end{longtable}}", ""])


def _sources_appendix(project: Path) -> str:
    out = ["\\section{Lean sources}", "The complete project sources that were audited."]
    for mod, f in project_modules(project).items():
        out += [f"\\subsection*{{\\texttt{{{tex_escape(str(f.relative_to(project)))}}}}}", _verbatim("leancode", f.read_text())]
    return "\n".join(out)


# ----------------------------------------------------------------------------- build

def _engine() -> list[str] | None:
    if which("tectonic"):
        return ["tectonic", "--keep-logs", "--keep-intermediates", "main.tex"]
    if which("latexmk") and which("xelatex"):
        return ["latexmk", "-xelatex", "-interaction=nonstopmode", "-halt-on-error", "main.tex"]
    return None


def _latex_errors(text: str) -> list[dict]:
    errs = []
    for m in re.finditer(r"^(?:error: )?(?P<file>[\w./-]+\.tex):(?P<line>\d+): (?P<msg>.+)$", text, re.M):
        errs.append({"file": m["file"], "line": int(m["line"]), "message": m["msg"].strip()})
    for m in re.finditer(r"^! (?P<msg>.+)\n(?:.*\n){0,4}?l\.(?P<line>\d+)", text, re.M):
        errs.append({"file": "main.tex", "line": int(m["line"]), "message": m["msg"].strip()})
    seen, out = set(), []
    for e in errs:
        k = (e["file"], e["line"], e["message"])
        if k not in seen:
            seen.add(k)
            out.append(e)
    return out


def build(ws: Path, out: Path, reuse_audit: bool = False) -> dict:
    project = ws / "lean"
    problems: list[str] = []
    sections = sorted((out / "sections").glob("*.tex")) if (out / "sections").is_dir() else []
    if not sections or not (out / "meta.json").exists():
        return {"ok": False, "stage": "input", "problems": ["no paper sources; run `qed paper init` first"]}
    meta = json.loads((out / "meta.json").read_text())
    texts = {f: f.read_text() for f in sections}

    # --- honesty pre-checks on the prose ------------------------------------------------------
    for f, text in texts.items():
        if TODO in text:
            problems.append(f"{f.name}: unresolved {TODO} marker(s)")
        clean = re.sub(r"(?<!\\)%.*", "", text)
        for m in re.finditer(r"\\begin\{(%s)\}(.*?)\\end\{\1\}" % "|".join(THEOREM_ENVS), clean, re.S):
            if "\\leanref{" not in m.group(2) and "\\unverified" not in m.group(2):
                line = clean[:m.start()].count("\n") + 1
                problems.append(f"{f.name}:{line}: {m.group(1)} is marked neither \\leanref{{...}} nor \\unverified")
    if TODO in json.dumps(meta):
        problems.append(f"meta.json: unresolved {TODO} marker(s)")
    stripped = {f: re.sub(r"(?<!\\)%.*", "", t) for f, t in texts.items()}
    names = list(dict.fromkeys(n for t in stripped.values() for n in re.findall(r"\\leanref\{([^}]+)\}", t)))
    stmt_names = [n for t in stripped.values() for n in re.findall(r"\\leanstatement\{([^}]+)\}", t)]
    lock = load_lock(project)["targets"]
    for n in lock:
        if n not in names:
            problems.append(f"locked main theorem {n} is never cited with \\leanref{{{n}}}")
    if problems:
        return {"ok": False, "stage": "precheck", "problems": problems}

    # --- audit: the single source of truth for every verification claim -------------------------
    saved = out / "audit" / "audit.json"
    if reuse_audit and saved.exists():
        report = json.loads(saved.read_text())
        import hashlib
        now = {m: hashlib.sha256(f.read_text(errors="replace").encode()).hexdigest() for m, f in project_modules(project).items()}
        if now != report.get("source_hashes"):
            return {"ok": False, "stage": "audit", "problems": ["Lean sources changed since the saved audit; rebuild without --no-audit"]}
    else:
        report = audit_project(project, list(dict.fromkeys(names + stmt_names)), use_lock="if_locked")
        write_reports(report, out / "audit")
    if not report["ok"]:
        return {"ok": False, "stage": "audit", "audit": {"verdict": report["verdict"], "checks": report["checks"]},
                "problems": ["the Lean project does not pass `qed audit`; a paper may only cite verified theorems"]
                + [f"{c['id']}: {c['summary']}" for c in report["checks"] if c["status"] == "fail"]}
    by = {t["name"]: t for t in report["targets"]}
    missing = [n for n in set(names + stmt_names) if n not in by or not by[n].get("exists")]
    if missing:
        return {"ok": False, "stage": "audit", "problems": [f"\\leanref/\\leanstatement of unknown theorem: {n}" for n in missing]}

    # --- assemble ------------------------------------------------------------------------------
    def expand(text: str) -> str:
        return re.sub(r"\\leanstatement\{([^}]+)\}", lambda m: _verbatim("leancode", by[m.group(1)]["statement"]), text)

    abstract = "\n".join(expand(t) for f, t in texts.items() if "abstract" in f.name)
    body = "\n\n".join(f"% --- {f.name}\n{expand(t)}" for f, t in texts.items() if "abstract" not in f.name)
    n_unverified = sum(len(re.findall(r"\\unverified", t)) for t in stripped.values())
    n_verified = sum(len(re.findall(r"\\leanref\{", t)) for t in stripped.values())
    appendix = [_audit_appendix(report, names), _dependency_graph(report, [n for n in names if n in lock] or names),
                _falsify_appendix(ws)]
    if meta.get("include_lean_sources", True):
        appendix.append(_sources_appendix(project))
    tex = (paths.TEMPLATES / "latex-arxiv" / "main.tex").read_text()
    for key, val in {"%%TITLE%%": meta["title"], "%%AUTHORS%%": " \\and ".join(meta.get("authors", [])),
                     "%%DATE%%": meta.get("date", "\\today"), "%%ABSTRACT%%": abstract,
                     "%%DISCLOSURE%%": _disclosure(report, n_verified, n_unverified), "%%BODY%%": body,
                     "%%APPENDIX%%": "\n\n".join(a for a in appendix if a)}.items():
        tex = tex.replace(key, val)
    build_dir = out / "build"
    build_dir.mkdir(exist_ok=True)
    (build_dir / "main.tex").write_text(tex)

    engine = _engine()
    if not engine:
        return {"ok": False, "stage": "latex", "problems": ["no Unicode LaTeX engine found (tectonic or xelatex); run `qed setup`"],
                "tex": str(build_dir / "main.tex")}
    r = run(engine, cwd=build_dir, timeout=1200)
    pdf = build_dir / "main.pdf"
    log = (build_dir / "main.log").read_text(errors="replace") if (build_dir / "main.log").exists() else ""
    if not r.ok or not pdf.exists():
        return {"ok": False, "stage": "latex", "errors": _latex_errors(r.text + "\n" + log), "raw_tail": r.text[-2500:],
                "tex": str(build_dir / "main.tex"),
                "problems": ["LaTeX failed; line numbers refer to build/main.tex — fix the corresponding paper/sections/*.tex"]}
    final = out / "paper.pdf"
    shutil.copy(pdf, final)
    shutil.copy(build_dir / "main.tex", out / "paper.tex")
    missing_glyphs = sorted(set(re.findall(r"Missing character: There is no (\S+)", log)))
    overfull = len(re.findall(r"^Overfull \\hbox", log, re.M))
    pages = re.search(r"Output written on .*\((\d+) pages?", log)
    return {"ok": True, "stage": "done", "pdf": str(final), "tex": str(out / "paper.tex"),
            "audit_report": str(out / "audit" / "audit.json"), "pages": int(pages.group(1)) if pages else None,
            "verified_statements": n_verified, "unverified_statements": n_unverified,
            "warnings": ([f"glyphs missing from the fonts (shown blank in the PDF): {' '.join(missing_glyphs)}"] if missing_glyphs else [])
            + ([f"{overfull} overfull line(s); long formulas or code may run into the margin"] if overfull else [])}


def cmd_paper(args) -> int:
    ws = _workspace(args)
    if not ws:
        print("qed paper: no .math-research workspace found")
        return 2
    out = Path(args.out).resolve() if args.out else ws / "paper"
    if args.action == "init":
        return cmd_init_paper(ws, out, args.json)
    res = build(ws, out, reuse_audit=args.no_audit)
    if args.json:
        print(json.dumps(res, indent=2, ensure_ascii=False))
    elif res["ok"]:
        print(f"paper built: {res['pdf']}  ({res['pages']} pages; {res['verified_statements']} Lean-verified statement(s), "
              f"{res['unverified_statements']} not formalized)")
        for w in res["warnings"]:
            print("  warning: " + w)
    else:
        print(f"paper NOT built (stage: {res['stage']})")
        for p in res.get("problems", []):
            print("  - " + p)
        for e in res.get("errors", [])[:15]:
            print(f"  {e['file']}:{e['line']}: {e['message']}")
        if res.get("raw_tail") and not res.get("errors"):
            print(res["raw_tail"])
    return 0 if res["ok"] else 1
