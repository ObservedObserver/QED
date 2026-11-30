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
from .audit import STANDARD_AXIOMS, audit_input_digest, audit_project, load_lock, project_modules, write_reports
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
    rows = "\n".join(f"\\texttt{{{tex_escape(c['id'])}}} & {tex_escape(c['status'])} & "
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
                + (f"Statement locked before proving; fingerprint \\texttt{{{t['locked_fingerprint'][7:23]}\\ldots}} matches the lock."
                   if t.get("locked_fingerprint") else f"Statement fingerprint \\texttt{{{t['fingerprint'][7:23]}\\ldots}}."),
                _verbatim("leancode", t["statement"]), "Raw output of \\texttt{\\#print axioms}:",
                _verbatim("rawoutput", t["raw_print_axioms"])]
    return "\n".join(out)


_AUX = re.compile(r"\.(match_\d+|proof_\d+|eq_\d+|eq_def|eq_unfold|_[^.]*|rec|casesOn|recOn|below|brecOn|noConfusion\w*|sizeOf_spec|injEq|inj)$")


def _dependency_graph(report: dict, names: list[str], max_nodes: int = 24, per_row: int = 4) -> str:
    """Layered picture of the project's theorems (definitions omitted, edges transitively reduced)."""
    deps = report.get("dependencies", {})

    def is_thm(n):
        return deps.get(n, {}).get("kind") == "theorem" and not _AUX.search(n) and not n.endswith(".congr_simp")

    def thm_uses(n, seen=None):
        """Theorems used by n, looking through definitions."""
        seen = seen if seen is not None else set()
        out = set()
        for u in deps.get(n, {}).get("uses", []):
            if u in seen:
                continue
            seen.add(u)
            if is_thm(u):
                out.add(u)
            elif u in deps:
                out |= thm_uses(u, seen)
        return out

    keep, todo = [], [n for n in names if is_thm(n)]
    while todo and len(keep) < max_nodes:
        n = todo.pop(0)
        if n in keep:
            continue
        keep.append(n)
        todo += sorted(thm_uses(n))
    if len(keep) < 2:
        return ""
    uses = {n: {u for u in thm_uses(n) if u in keep and u != n} for n in keep}
    reach: dict = {}

    def r(n, stack=()):
        if n not in reach:
            reach[n] = set()
            for u in uses[n]:
                if u not in stack:
                    reach[n] |= {u} | r(u, stack + (n,))
        return reach[n]

    for n in keep:
        r(n)
    edges = {n: {u for u in uses[n] if not any(u in reach[w] for w in uses[n] if w != u)} for n in keep}
    depth = {n: 0 for n in keep}
    for _ in keep:  # longest-path layering: a theorem sits above everything it uses
        for n in keep:
            for u in edges[n]:
                depth[n] = max(depth[n], depth[u] + 1)
    top = max(depth.values())
    layers: dict = {}
    for n in keep:
        layers.setdefault(top - depth[n], []).append(n)
    common = _common_prefix(keep)
    ids = {n: f"n{i}" for i, n in enumerate(keep)}
    lines = ["\\section{Dependency structure}",
             "An arrow points from a theorem to a project theorem its Lean proof uses directly (definitions, "
             "Mathlib lemmas and implied arrows are omitted). Green nodes are statements cited in this paper."
             + (f" Names are relative to the namespace \\texttt{{{tex_escape(common.rstrip('.'))}}}." if common else "")
             + (f" Only the first {max_nodes} theorems are shown." if len(keep) >= max_nodes else ""), "",
             "\\begin{center}\\resizebox{\\ifdim\\width>\\linewidth\\linewidth\\else\\width\\fi}{!}{%",
             "\\begin{tikzpicture}[>=Stealth, every node/.style={font=\\ttfamily\\small, inner sep=4pt, rounded corners=2pt},",
             "  thm/.style={draw=qedblue, thick, fill=white}, main/.style={draw=qedgreen, very thick, fill=qedgreen!8!white}]"]
    y = 0.0
    for layer in sorted(layers):
        ns = sorted(layers[layer])
        rows = [ns[i:i + per_row] for i in range(0, len(ns), per_row)]
        for row in rows:
            for i, n in enumerate(row):
                x = (i - (len(row) - 1) / 2) * 5.4
                lines.append(f"  \\node[{'main' if n in names else 'thm'}] ({ids[n]}) at ({x:.2f},{y:.2f}) {{{tex_escape(n[len(common):])}}};")
            y -= 1.25
        y -= 0.9
    lines.append("  \\begin{scope}[on background layer]")
    for n in keep:
        for u in sorted(edges[n]):
            lines.append(f"    \\draw[->, qedgray] ({ids[n]}) -- ({ids[u]});")
    lines += ["  \\end{scope}", "\\end{tikzpicture}}\\end{center}", ""]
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
        verdict = {"counterexample_found": "\\textcolor{qedred}{refuted}", "no_counterexample": "survived",
                   "undefined": "undefined", "error": "script error"}.get(r["verdict"], r["verdict"])
        # Rows start with {} so that a label beginning with "(" is not parsed as a rule option.
        rows.append(f"{{}}{tex_escape(r.get('label') or f.stem)} & \\texttt{{{tex_escape(claim[:80])}}} & {verdict} & "
                    f"{r.get('checked') if r.get('checked') is not None else '?'} \\\\")
        for tag, val in (("domain", dom[:160]), ("counterexample", (cx[:240] + (" …" if len(cx) > 240 else "")) if r.get("counterexamples") else "")):
            if val:
                rows.append(f"{{}} & \\multicolumn{{3}}{{@{{}}p{{0.68\\linewidth}}@{{}}}}{{\\footnotesize\\raggedright {tag}: "
                            f"\\texttt{{{tex_escape(val)}}}}} \\\\")
        rows.append("\\addlinespace")
    if not rows:
        return ""
    return "\n".join(["\\section{Numerical experiments}",
                      "Claims tested with \\texttt{qed falsify} during the research run. ``Survived'' means no counterexample was found in "
                      "the stated finite range; it is evidence, not proof.", "",
                      "{\\small\\begin{longtable}{@{}>{\\raggedright}p{0.3\\linewidth}p{0.4\\linewidth}lr@{}}\\toprule",
                      "Label & Claim & Outcome & Cases \\\\\\midrule", *rows,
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


def _split_comment(line: str) -> tuple[str, str]:
    """Split a LaTeX line into (code, comment), handling escaped `\\%` and `\\\\`."""
    i, n = 0, len(line)
    while i < n:
        if line[i] == "\\":
            i += 2
            continue
        if line[i] == "%":
            return line[:i], line[i:]
        i += 1
    return line, ""


def _strip_comments(text: str) -> str:
    return "\n".join(_split_comment(ln)[0] for ln in text.splitlines()) + ("\n" if text.endswith("\n") else "")


def _saved_audit_problem(project: Path, report: dict) -> str | None:
    try:
        expected = audit_input_digest(project, use_lock="if_locked", targets_only=False, clean=True)
    except (OSError, ValueError, KeyError) as e:
        return f"cannot read sources or Lake configuration (lakefile.toml or lakefile.lean): {e}; rebuild without --no-audit"
    saved = report.get("input_digest")
    if not isinstance(saved, dict) or saved.get("version") != expected["version"]:
        return "saved audit report lacks a current input digest; rebuild without --no-audit"
    if saved != expected:
        changed = []
        if saved.get("sources") != expected["sources"]:
            changed.append("sources")
        config = saved.get("config")
        if isinstance(config, dict):
            changed.extend(name for name, digest in expected["config"].items()
                           if name not in config or config[name] != digest)
        else:
            changed.append("config")
        if saved.get("mode") != expected["mode"]:
            changed.append("mode")
        reason = ", ".join(changed) or "digest"
        return f"audit inputs changed since the saved audit ({reason}); rebuild without --no-audit"
    # Older reports could mark an interrupted replay as skipped and still accept.
    if report["ok"] and not any(c["id"] == "kernel_replay" and c["status"] == "pass" for c in report["checks"]):
        return "The saved audit has incomplete kernel_replay. Rebuild without --no-audit."
    return None


def build(ws: Path, out: Path, reuse_audit: bool = False) -> dict:
    project = ws / "lean"
    problems: list[str] = []
    sections = sorted((out / "sections").glob("*.tex")) if (out / "sections").is_dir() else []
    if not sections or not (out / "meta.json").exists():
        return {"ok": False, "stage": "input", "problems": ["no paper sources; run `qed paper init` first"]}
    meta = json.loads((out / "meta.json").read_text())
    texts = {f: f.read_text() for f in sections}

    saved = out / "audit" / "audit.json"
    report = None
    if reuse_audit and saved.exists():
        report = json.loads(saved.read_text())
        problem = _saved_audit_problem(project, report)
        if problem:
            return {"ok": False, "stage": "audit", "problems": [problem]}

    # --- honesty pre-checks on the prose ------------------------------------------------------
    stripped = {f: _strip_comments(t) for f, t in texts.items()}
    for f, text in texts.items():
        if TODO in text:
            problems.append(f"{f.name}: unresolved {TODO} marker(s)")
        clean = stripped[f]
        for m in re.finditer(r"\\begin\{(%s)\}(.*?)\\end\{\1\}" % "|".join(THEOREM_ENVS), clean, re.S):
            body_m = m.group(2)
            n_markers = len(re.findall(r"\\leanref\{[^}]+\}", body_m)) + len(re.findall(r"\\unverified(?![A-Za-z])", body_m))
            if n_markers == 0:
                line = clean[:m.start()].count("\n") + 1
                problems.append(f"{f.name}:{line}: {m.group(1)} is marked neither \\leanref{{...}} nor \\unverified")
            elif n_markers > 1:
                line = clean[:m.start()].count("\n") + 1
                problems.append(f"{f.name}:{line}: {m.group(1)} must carry exactly one marker (\\leanref{{...}} or \\unverified), found {n_markers}")
    if TODO in json.dumps(meta):
        problems.append(f"meta.json: unresolved {TODO} marker(s)")
    names = list(dict.fromkeys(n for t in stripped.values() for n in re.findall(r"\\leanref\{([^}]+)\}", t)))
    stmt_names = [n for t in stripped.values() for n in re.findall(r"\\leanstatement\{([^}]+)\}", t)]
    for n in load_lock(project)["targets"]:
        if n not in names:
            problems.append(f"locked main theorem {n} is never cited with \\leanref{{{n}}}")
    if problems:
        return {"ok": False, "stage": "precheck", "problems": problems}

    if report is None:
        report = audit_project(project, list(dict.fromkeys(names + stmt_names)), use_lock="if_locked")
        write_reports(report, out / "audit")
    if not report["ok"]:
        return {"ok": False, "stage": "audit", "audit": {"verdict": report["verdict"], "checks": report["checks"]},
                "problems": [f"Lean audit {report['verdict'].lower()}. A paper requires an accepted audit."]
                + [f"{c['id']}: {c['summary']}" for c in report["checks"] if c["status"] in ("fail", "incomplete")]}
    by = {t["name"]: t for t in report["targets"]}
    missing = [n for n in set(names + stmt_names) if n not in by or not by[n].get("exists")]
    if missing:
        return {"ok": False, "stage": "audit", "problems": [f"\\leanref/\\leanstatement of unknown theorem: {n}" for n in missing]}

    # --- assemble ------------------------------------------------------------------------------
    def expand(text: str) -> str:
        out_lines = []
        for ln in text.splitlines():
            code, comment = _split_comment(ln)
            code = re.sub(r"\\leanstatement\{([^}]+)\}", lambda m: _verbatim("leancode", by[m.group(1)]["statement"]), code)
            out_lines.append(code + comment)
        return "\n".join(out_lines) + ("\n" if text.endswith("\n") else "")

    abstract = "\n".join(expand(t) for f, t in texts.items() if "abstract" in f.name)
    body = "\n\n".join(f"% --- {f.name}\n{expand(t)}" for f, t in texts.items() if "abstract" not in f.name)
    n_unverified = sum(len(re.findall(r"\\unverified", t)) for t in stripped.values())
    n_verified = sum(len(re.findall(r"\\leanref\{", t)) for t in stripped.values())
    appendix = [_audit_appendix(report, names), _dependency_graph(report, names),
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
