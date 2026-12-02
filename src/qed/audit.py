"""`qed audit` / `qed lock`: the zero-cheating verifier.

A proof is ACCEPTED only if all of the following hold:

  1. source_scan          no sorry/admit/axiom/native_decide/unsafe escape hatches in project sources
  2. build                a clean `lake build` of every project module succeeds
  3. kernel_sorry         no audited declaration depends on `sorryAx` (read from the environment, not text)
  4. axioms               targets depend only on propext / Classical.choice / Quot.sound; no project axioms
  5. statement_integrity  each target is a `theorem` whose statement fingerprint equals the locked one
  6. kernel_replay        `leanchecker` re-checks every project module with declarations in a fresh kernel

Exit code 0 = accepted, 1 = rejected, 2 = usage or infrastructure error.
"""

from __future__ import annotations

import ast
import hashlib
import json
import os
import re
import shutil
import tempfile
import time
from pathlib import Path

from . import diagnose, lexer, paths
from .proc import (Result, default_build_jobs, default_rss_budget_mb, file_lock, lean_memory_mb,
                   run, single_lean_rss_budget_mb)

STANDARD_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
LOCK_NAME = "qed-lock.json"
FINGERPRINT_VERSION = 2
AUDIT_INPUT_DIGEST_VERSION = 1
TEMPLATE = paths.LEAN_HELPERS / "QedAudit.lean.tmpl"
_MISSING_LEANCHECKER = re.compile(
    r"""^(?:error: )?(?:(?:(?:could not|failed to) execute (?:external process )?|command not found: )"""
    r"""['"]?leanchecker['"]?(?=$|:\s)|leanchecker: command not found$)""", re.I | re.M
)


# ----------------------------------------------------------------------------- project layout

# Keep strings intact so comments, newlines and table headers inside a value
# cannot change the layout we read. Whitespace between tokens is insignificant.
_TOML_TOKENS = re.compile(r"""
    '''.*?''' | "{3}(?:\\.|(?!"{3})[^\\])*"{3}   # multiline strings
  | '[^'\n]*' | "(?:\\.|[^"\\\n])*"             # single-line strings
  | \#[^\n]* | \n | [\[\]{},=]                  # comments and delimiters
  | [^\s\[\]{},=\#'"]+ | \S                     # bare keys and values
""", re.X | re.S)


def _toml_statements(text: str):
    """Group tokens across multiline values, preserving quoted strings and dropping comments."""
    tokens = []
    depth = 0
    for match in _TOML_TOKENS.finditer(text + "\n"):
        token = match[0]
        if token.startswith("#"):
            continue
        if token == "\n":
            if tokens and depth == 0:
                yield tokens
                tokens = []
            continue
        if token in ("[", "{"):
            depth += 1
        elif token in ("]", "}"):
            depth -= 1
        tokens.append(token)
    if tokens:
        raise ValueError("unbalanced table or array in Lake configuration")


def _read_layout_toml(path: Path) -> dict:
    text = path.read_text(encoding="utf-8")
    try:
        import tomllib
    except ModuleNotFoundError:  # Python 3.9 and 3.10
        pass
    else:
        return tomllib.loads(text)

    # Only package paths and lean_lib source roots are needed for layout discovery.
    data = {"lean_lib": []}
    section = data
    for tokens in _toml_statements(text):
        if tokens[0] == "[":
            section = None
            if tokens == ["[", "[", "lean_lib", "]", "]"]:
                section = {}
                data["lean_lib"].append(section)
            continue
        key = tokens[0].strip("\"'")
        if section is None or key not in ("srcDir", "buildDir", "leanLibDir", "irDir", "name", "roots"):
            continue
        if tokens[1:2] != ["="]:
            raise ValueError(f"invalid Lake layout setting: {key}")
        # TOML single-quoted strings preserve backslashes. Basic strings and arrays
        # of strings share Python literal syntax, including a trailing array comma.
        parts = []
        for token in tokens[2:]:
            if token.startswith(("'''", '"""')):
                raise ValueError(f"expected a single-line string for Lake {key}")
            parts.append(repr(token[1:-1]) if token.startswith("'") else token)
        try:
            value = ast.literal_eval(" ".join(parts))
        except (SyntaxError, ValueError) as exc:
            raise ValueError(f"invalid Lake layout setting: {key}") from exc
        if key == "roots":
            if not isinstance(value, list) or not all(isinstance(root, str) for root in value):
                raise ValueError("Lake roots must be an array of strings")
        elif not isinstance(value, str):
            raise ValueError(f"Lake {key} must be a string")
        section[key] = value
    return data


def _package_config(project: Path, *, use_lake: bool = False) -> dict:
    toml = project / "lakefile.toml"
    lean = project / "lakefile.lean"
    if not (toml.is_file() or lean.is_file()):
        return {}
    if not use_lake and toml.is_file() and not lean.is_file():
        return _read_layout_toml(toml)

    # translate-config loads only this package, without building its dependencies.
    with tempfile.TemporaryDirectory(prefix="qed-layout-") as tmp:
        config = Path(tmp) / "layout.toml"
        result = run(["lake", "translate-config", "toml", config], cwd=project, timeout=60,
                     max_rss_mb=single_lean_rss_budget_mb())
        if not result.ok:
            raise ValueError(f"Lake could not resolve the package layout: {result.text.strip()}")
        return _read_layout_toml(config)


def _artifact_dirs(project: Path) -> tuple[Path, Path, Path]:
    config = _package_config(project)
    build = project / config.get("buildDir", ".lake/build")
    return build, build / config.get("leanLibDir", "lib/lean"), build / config.get("irDir", "ir")


def _dependency_lib_dir(pkg: Path) -> Path:
    """Read a shared dependency's artifact path without executing its Lake configuration."""
    toml = pkg / "lakefile.toml"
    config = _read_layout_toml(toml) if toml.is_file() else {}
    return pkg / config.get("buildDir", ".lake/build") / config.get("leanLibDir", "lib/lean")


def lib_roots(project: Path, *, require_config: bool = False) -> list[tuple[str, Path]]:
    """[(root module name, source dir)] for every lean_lib of the Lake project."""
    try:
        data = _package_config(project, use_lake=require_config)
    except ValueError:
        if require_config:
            raise
        # Offline diagnostics can still locate conventional libraries before setup.
        toml = project / "lakefile.toml"
        if toml.is_file():
            blocks = toml.read_text().split("[[lean_lib]]")[1:]
            pattern = r'^\s*name\s*=\s*"([^"]+)"'
            return [(m[1], project) for block in blocks if (m := re.search(pattern, block, re.M))]
        lean = project / "lakefile.lean"
        return [(m[1], project) for m in re.finditer(r"lean_lib\s+«?([\w.]+)»?", lean.read_text())]
    package_src = project / data.get("srcDir", ".")
    return [(root, package_src / lib.get("srcDir", "."))
            for lib in data.get("lean_lib", []) for root in lib.get("roots", [lib["name"]])]


def project_modules(project: Path) -> dict[str, Path]:
    """module name -> source file, for every .lean file belonging to a library root."""
    mods: dict[str, Path] = {}
    for root, src in lib_roots(project):
        base = src / Path(*root.split("."))
        f = base.with_suffix(".lean")
        if f.exists():
            mods[root] = f
        if base.is_dir():
            for p in sorted(base.rglob("*.lean")):
                rel = p.relative_to(src).with_suffix("")
                if any(part.startswith(".") for part in rel.parts):
                    continue
                mods[".".join(rel.parts)] = p
    return mods


def audit_input_digest(project: Path, *, use_lock: bool | str = True, targets_only: bool = False,
                       clean: bool = True, mods: dict[str, Path] | None = None) -> dict:
    """Identify the exact sources, project configuration and mode used for an audit."""
    mods = project_modules(project) if mods is None else mods
    sources = {mod: hashlib.sha256(path.read_bytes()).hexdigest() for mod, path in sorted(mods.items())}
    config = {}
    for name in (LOCK_NAME, "lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"):
        path = project / name
        config[name] = hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None
    inputs = {"version": AUDIT_INPUT_DIGEST_VERSION, "sources": sources, "config": config,
              "mode": {"use_lock": use_lock, "targets_only": bool(targets_only), "clean": bool(clean)}}
    canonical = json.dumps(inputs, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return {**inputs, "digest": "sha256:" + hashlib.sha256(canonical).hexdigest()}


def toolchain_info(project: Path) -> dict:
    info = {"lean_toolchain": None, "mathlib": None}
    tc = project / "lean-toolchain"
    if tc.exists():
        info["lean_toolchain"] = tc.read_text().strip()
    try:
        for p in json.loads((project / "lake-manifest.json").read_text())["packages"]:
            if p["name"] == "mathlib":
                info["mathlib"] = f'{p.get("inputRev") or ""} ({p.get("rev", "")[:12]})'.strip()
    except Exception:
        pass
    return info


def uncached_imports(project: Path, mods: dict[str, Path]) -> list[dict]:
    """Imports of dependency modules (e.g. Mathlib.*) that have no precompiled .olean.

    Building those would silently compile large parts of Mathlib from source: hours of CPU
    and gigabytes of disk. QED refuses instead and tells the caller how to fetch the cache.
    """
    if os.environ.get("QED_ALLOW_SOURCE_BUILD") == "1":
        return []
    pkgs = project / ".lake" / "packages"
    if not pkgs.is_dir():
        lakefile = next((project / n for n in ("lakefile.toml", "lakefile.lean") if (project / n).exists()), None)
        if lakefile is None or "require" not in lexer.strip_comments_and_strings(lakefile.read_text()).replace("#", " "):
            return []
        # Dependencies declared but not present: Lake would clone and compile them from scratch.
        return [{"file": lakefile.name, "line": 1, "col": 0, "severity": "error", "category": "missing_import", "module": "(dependencies)",
                 "message": "the project's dependencies are not installed (.lake/packages is missing); refusing to let Lake clone and build them",
                 "hint": f"Run `qed link {project}` to reuse the Mathlib installed by `qed setup`, then fetch compiled modules with "
                         "`qed cache get Mathlib.Tactic` or `qed cache get --all`."}]
    packages = [pkg for pkg in pkgs.iterdir() if pkg.is_dir()]
    missing = []
    lib_dirs = {}
    for mod, f in mods.items():
        text = lexer.strip_comments_and_strings(f.read_text(errors="replace"))
        for ln, line in enumerate(text.splitlines(), 1):
            m = re.match(r"\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.«»']+)", line)
            if not m or m.group(1) in mods:
                continue
            name = m.group(1)
            rel = Path(*name.split("."))
            source = rel.with_suffix(".lean")
            pkg = next((pkg for pkg in packages if (pkg / source).is_file()), None)
            if pkg is None:
                continue
            if pkg not in lib_dirs:
                try:
                    lib_dirs[pkg] = _dependency_lib_dir(pkg)
                except (ValueError, OSError):
                    lib_dirs[pkg] = None
            if lib_dirs[pkg] is None or not (lib_dirs[pkg] / rel.with_suffix(".olean")).is_file():
                missing.append({"file": str(f.relative_to(project)), "line": ln, "col": 0, "severity": "error",
                                "category": "missing_import", "module": name,
                                "message": f"import {name}: no precompiled cache for this module (building it from source is refused)",
                                "hint": f"Fetch this module with `qed cache get {name}`. For the full cache use `qed cache get --all`."})
    return missing


# ----------------------------------------------------------------------------- environment dump

def _lean_name_literal(name: str) -> str:
    return "`" + ".".join(f"«{p}»" if not re.fullmatch(r"[A-Za-z_][\w']*", p) else p for p in name.split("."))


def dump_environment(project: Path, modules: list[str], targets: list[str], timeout: int) -> dict:
    """Elaborate a generated file that imports every project module and dumps constants as JSON."""
    roots = sorted({m.split(".")[0] for m in modules})
    text = TEMPLATE.read_text()
    text = text.replace("/-IMPORTS-/", "\n".join(f"import {m}" for m in modules))
    text = text.replace("/-ROOTS-/", ", ".join(_lean_name_literal(r) for r in roots))
    raw_cmds = []
    for t in targets:
        raw_cmds.append(f'#eval IO.println "QED_RAW_BEGIN {t}"\n#print axioms {t}\n#eval IO.println "QED_RAW_END"')
    text = text.replace("/-RAW-/", "\n".join(raw_cmds))
    tmp = project / ".lake" / "qed-audit"
    tmp.mkdir(parents=True, exist_ok=True)
    f = tmp / "QedAuditTmp.lean"
    f.write_text(text)
    mem = lean_memory_mb()
    rss_cap = single_lean_rss_budget_mb()
    lean_cmd = ["lake", "env", "lean", *(["-M", str(mem)] if mem else []), str(f)]
    r = run(lean_cmd, cwd=project, timeout=timeout, max_rss_mb=rss_cap)
    consts, raw = None, {}
    cur = None
    for line in r.out.splitlines():
        if line.startswith("QED_AUDIT_JSON "):
            consts = json.loads(line[len("QED_AUDIT_JSON "):])
        elif line.startswith("QED_RAW_BEGIN "):
            cur = line[len("QED_RAW_BEGIN "):].strip()
            raw[cur] = []
        elif line.startswith("QED_RAW_END"):
            cur = None
        elif cur is not None:
            raw[cur].append(re.sub(r"^.*QedAuditTmp\.lean:\d+:\d+:\s*", "", line))
    return {"ok": consts is not None, "constants": consts or [], "raw_axioms": {k: "\n".join(v).strip() for k, v in raw.items()},
            "output": r.text, "timed_out": r.timed_out, "memory_exceeded": r.memory_exceeded}


def fingerprint(target: str, by_name: dict, algo_version: int = FINGERPRINT_VERSION) -> dict | None:
    """Hash of the target's type plus every project definition its statement depends on.

    Proofs of project *theorems* are irrelevant to what a statement means, so only
    their types are followed; for definitions the body is part of the meaning.
    """
    if algo_version not in (1, 2):
        raise ValueError(f"unsupported fingerprint version: {algo_version}")

    def expr(decl, field):
        return decl.get(field + "_v1", decl[field]) if algo_version == 1 else decl[field]

    c = by_name.get(target)
    if c is None:
        return None
    seen, order, todo = set(), [], list(c["type_deps"])
    while todo:
        n = todo.pop()
        if n in seen or n not in by_name:
            continue
        seen.add(n)
        d = by_name[n]
        order.append(n)
        todo.extend(d["type_deps"])
        todo.extend(d["extra_deps"])
        if d["kind"] in ("def", "opaque"):
            todo.extend(d["value_deps"])
    h = hashlib.sha256()
    h.update(f"target|{target}|{expr(c, 'type_str')}\n".encode())
    for n in sorted(order):
        d = by_name[n]
        body = expr(d, "value_str") if d["kind"] in ("def", "opaque") else ""
        h.update(f"dep|{n}|{d['kind']}|{expr(d, 'type_str')}|{body}\n".encode())
    return {"fingerprint": "sha256:" + h.hexdigest(), "fingerprint_version": algo_version, "statement": c["pp"],
            "depends_on_definitions": sorted(n for n in order if not by_name[n]["internal"])}


# ----------------------------------------------------------------------------- lock

def stored_fingerprint_version(entry: dict) -> int:
    return int(entry.get("fingerprint_version", 1))


def fingerprint_matches(stored: dict, current: dict) -> bool:
    version = stored_fingerprint_version(stored)
    if version == current["fingerprint_version"]:
        return stored["fingerprint"] == current["fingerprint"]
    return version == 1 and stored["fingerprint"] == current["fingerprint_v1"]


def load_lock(project: Path) -> dict:
    f = project / LOCK_NAME
    if f.exists():
        return json.loads(f.read_text())
    return {"version": 1, "targets": {}}


def cmd_lock(args) -> int:
    project = Path(args.project).resolve() if args.project else paths.find_lean_project()
    if not project or not (args.theorem or args.migrate):
        print("qed lock: need a Lake project (--project) and --theorem NAME or --migrate")
        return 2
    with file_lock(project / ".lake" / "qed-audit.lock"):
        return _cmd_lock(project, args)


def _topo_order(mods: dict[str, Path]) -> list[str]:
    """Order project modules with local dependencies before dependents (cycle-safe)."""
    deps: dict[str, set[str]] = {}
    for m, f in mods.items():
        local: set[str] = set()
        for line in lexer.strip_comments_and_strings(f.read_text(errors="replace")).splitlines():
            mm = re.match(r"\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.«»']+)", line)
            if mm and mm.group(1) in mods and mm.group(1) != m:
                local.add(mm.group(1))
        deps[m] = local
    order: list[str] = []
    remaining = {m: set(d) for m, d in deps.items()}
    while remaining:
        ready = sorted(m for m, d in remaining.items() if not d)
        if not ready:
            ready = [sorted(remaining)[0]]
        for m in ready:
            order.append(m)
            del remaining[m]
        for d in remaining.values():
            d.difference_update(ready)
    return order


def _build_modules(project: Path, mods: dict[str, Path], timeout: int) -> Result:
    """Build project modules with bounded parallelism and a hard process-group RSS cap."""
    jobs = default_build_jobs()
    rss_cap = default_rss_budget_mb()
    ordered = _topo_order(mods)
    if jobs <= 0 or len(ordered) <= 1:
        return run(["lake", "build", *ordered], cwd=project, timeout=timeout, max_rss_mb=rss_cap)
    t0 = time.time()
    outs, errs = [], []
    last_cmd = ["lake", "build", *ordered]
    peak_rss = 0
    for i in range(0, len(ordered), jobs):
        batch = ordered[i:i + jobs]
        left = max(1.0, timeout - (time.time() - t0))
        r = run(["lake", "build", *batch], cwd=project, timeout=left, max_rss_mb=rss_cap)
        last_cmd = r.cmd
        peak_rss = max(peak_rss, r.peak_rss_mb)
        if r.out:
            outs.append(r.out)
        if r.err:
            errs.append(r.err)
        if not r.ok:
            return Result(last_cmd, r.rc, "\n".join(outs), "\n".join(errs), time.time() - t0,
                          timed_out=r.timed_out, memory_exceeded=r.memory_exceeded, peak_rss_mb=peak_rss)
    return Result(last_cmd, 0, "\n".join(outs), "\n".join(errs), time.time() - t0,
                  timed_out=False, memory_exceeded=False, peak_rss_mb=peak_rss)


def _cmd_lock(project: Path, args) -> int:
    try:
        lock = load_lock(project)
    except json.JSONDecodeError as e:
        if not args.migrate or e.doc.strip():
            raise
        lock = {"targets": {}}
    targets = args.theorem or list(lock.get("targets", {}))
    if args.migrate and not targets:
        lock_file = str(project / LOCK_NAME)
        print(json.dumps({"ok": False, "error": "no_locked_targets", "lock_file": lock_file, "results": []})
              if args.json else f"qed lock --migrate: no locked targets found in {lock_file}")
        return 2
    changed = False
    mods = project_modules(project)
    pre = uncached_imports(project, mods)
    b = _build_modules(project, mods, args.timeout) if not pre else None
    if pre or not b.ok:
        diags = pre or diagnose.parse(b.text, b.timed_out, b.memory_exceeded)
        out = {"ok": False, "error": "build_failed", "diagnostics": diags}
        print(json.dumps(out, indent=2) if args.json else
              "qed lock: the project must compile before a statement can be locked (use `sorry` for the proof).\n"
              + render_diagnostics(diags))
        return 1
    env = dump_environment(project, list(mods), targets, args.timeout)
    if not env["ok"]:
        print("qed lock: could not read the Lean environment:\n" + env["output"][-3000:])
        return 2
    by_name = {c["name"]: c for c in env["constants"]}
    results, rc = [], 0
    for t in targets:
        fp = fingerprint(t, by_name)
        if fp is None or by_name[t]["kind"] != "theorem":
            results.append({"theorem": t, "locked": False, "error": "not a theorem in this project"
                            if fp else "no such declaration in this project"})
            rc = 1
            continue
        old = lock["targets"].get(t)
        if args.migrate and old is None:
            results.append({"theorem": t, "locked": False, "error": "no existing lock to migrate"})
            rc = 1
            continue
        now = time.strftime("%Y-%m-%dT%H:%M:%S%z")
        entry = {**fp, "module": by_name[t]["module"], "locked_at": now}
        if old:
            old_ver = stored_fingerprint_version(old)
            compared = fingerprint(t, by_name, 1) if old_ver == 1 else fp
            matches = fingerprint_matches(old, compared)
            if not matches and (args.migrate or not args.force):
                results.append({"theorem": t, "locked": False, "error": "already locked with a different statement",
                                "locked_statement": old["statement"], "current_statement": fp["statement"]})
                rc = 1
                continue
            if matches:
                if old_ver == FINGERPRINT_VERSION or not (args.migrate or args.force):
                    results.append({"theorem": t, "locked": True, **old})
                    continue
                entry["locked_at"] = old.get("locked_at", now)
                entry["migrated_from"] = {"fingerprint_version": old_ver, "fingerprint": old["fingerprint"], "migrated_at": now}
        lock["targets"][t] = entry
        changed = True
        results.append({"theorem": t, "locked": True, **entry})
    if changed:
        (project / LOCK_NAME).write_text(json.dumps(lock, indent=2, ensure_ascii=False) + "\n")
    if args.json:
        print(json.dumps({"ok": rc == 0, "lock_file": str(project / LOCK_NAME), "results": results}, indent=2, ensure_ascii=False))
    else:
        for r in results:
            if r["locked"]:
                print(f"locked {r['theorem']}\n  statement:   {r['statement']}\n  fingerprint: {r['fingerprint']}")
            else:
                print(f"NOT locked {r['theorem']}: {r['error']}")
        print(f"lock file: {project / LOCK_NAME}")
    return rc


# ----------------------------------------------------------------------------- audit

def _check(checks: list, cid: str, status: str, summary: str, **extra) -> None:
    checks.append({"id": cid, "status": status, "summary": summary, **extra})


def audit_project(project: Path, targets: list[str], **kw) -> dict:
    """Audit a Lake project (see module docstring). Concurrent audits of one project are serialized."""
    with file_lock(project / ".lake" / "qed-audit.lock"):
        return _audit_project(project, targets, **kw)


def _clean_modules(lean_dir: Path, ir_dir: Path, mod_names) -> None:
    """Invalidate Lake's module outputs and their hash and trace sidecars."""
    outputs = ((lean_dir, {"olean", "olean.server", "olean.private", "ilean", "ir", "ir.sig", "trace"}),
               (ir_dir, {"c", "c.o", "c.o.export", "c.o.noexport", "o", "bc", "bc.o", "ltar",
                         "setup.json", "irsetup.json"}))
    for mod in mod_names:
        rel = Path(*mod.split("."))
        for root, extensions in outputs:
            for artifact in (root / rel.parent).glob(f"{rel.name}.*"):
                ext = artifact.name[len(rel.name) + 1:]
                if ext.removesuffix(".hash").removesuffix(".trace") in extensions or ext in ("hash", "trace"):
                    artifact.unlink(missing_ok=True)


def _scope_modules(targets: list[str], mods: dict[str, Path]) -> dict[str, Path]:
    """Narrow a targets-only audit to the candidate modules declaring `targets` and their import closure.

    Falls back to all project modules whenever a target cannot be statically located
    (for instance, a macro-generated declaration).
    """
    if not targets or len(mods) <= 1:
        return mods
    stripped = {m: lexer.strip_comments_and_strings(f.read_text(errors="replace")) for m, f in mods.items()}
    roots: set[str] = set()
    for t in targets:
        leaf = t.split(".")[-1].strip("«»")
        if not leaf:
            return mods
        esc = re.escape(leaf)
        decl_re = re.compile(
            rf"\b(?:theorem|lemma|def|abbrev|opaque|axiom|structure|inductive)\s+"
            rf"(?:[\w.«»']+\.)?(?:«{esc}»|{esc})(?=[\s:({{\[⦃\n]|$)"
        )
        prefix_hits = [m for m, text in stripped.items() if t.startswith(m + ".") and decl_re.search(text)]
        hits = prefix_hits or [m for m, text in stripped.items() if decl_re.search(text)]
        if not hits:
            return mods
        roots.update(hits)
    closure = _import_closure(roots, mods)
    scoped = {m: mods[m] for m in sorted(closure) if m in mods}
    return scoped or mods


def _audit_project(project: Path, targets: list[str], *, use_lock: bool | str = True, targets_only: bool = False,
                   clean: bool = True, timeout: int = 1800, _force_full: bool = False) -> dict:
    t0 = time.time()
    checks: list = []
    report = {"tool": "qed audit", "project": project.name, "targets": [], "checks": checks,
              "diagnostics": [], "standard_axioms": list(STANDARD_AXIOMS), **toolchain_info(project)}
    mods = project_modules(project)
    active_mods = _scope_modules(targets, mods) if (targets_only and targets and not _force_full) else mods
    report["input_digest"] = audit_input_digest(project, use_lock=use_lock, targets_only=targets_only,
                                               clean=clean, mods=active_mods)
    if not mods:
        _check(checks, "build", "fail", "no Lean library modules found in this Lake project")
        return _finish(report, t0)

    scoped = len(active_mods) < len(mods)

    # 1. textual scan ---------------------------------------------------------------------------
    findings = []
    sources = {}
    for mod, f in active_mods.items():
        src = f.read_text(errors="replace")
        sources[mod] = hashlib.sha256(src.encode()).hexdigest()
        for x in lexer.scan(src):
            findings.append({"file": str(f.relative_to(project)), "module": mod, **x})
    report["source_hashes"] = sources
    errs = [x for x in findings if x["severity"] == "error"]
    _check(checks, "source_scan", "fail" if errs else "pass",
           f"{len(errs)} forbidden construct(s) in sources" if errs else f"{len(active_mods)} file(s) scanned, no forbidden constructs",
           findings=findings)

    # 2. clean build ----------------------------------------------------------------------------
    uncached = uncached_imports(project, active_mods)
    if uncached:
        report["diagnostics"] = uncached
        _check(checks, "build", "fail", "not built: import of uncached module(s) " + ", ".join(sorted({d["module"] for d in uncached})),
               error_categories={"missing_import": len(uncached)})
        for cid in ("kernel_sorry", "axioms", "statement_integrity", "kernel_replay"):
            _check(checks, cid, "skip", "not run because the project was not built")
        return _finish(report, t0)
    try:
        build_dir, lean_dir, ir_dir = _artifact_dirs(project)
        if clean:
            clean_names = set(active_mods)
            if not targets_only:
                # Preserve whole-tree cleanup for Lake's dedicated default build dir.
                # User-configured build dirs can contain sources or other projects.
                if build_dir == project / ".lake/build" and build_dir.is_dir():
                    shutil.rmtree(build_dir)
                # Include stale oleans under the package's library roots. A custom
                # output directory can overlap source or dependency directories.
                for root, _ in lib_roots(project):
                    clean_names.add(root)
                    module_dir = lean_dir.joinpath(*root.split("."))
                    clean_names.update(".".join(f.relative_to(lean_dir).with_suffix("").parts)
                                       for f in module_dir.rglob("*.olean"))
            _clean_modules(lean_dir, ir_dir, clean_names)
    except (OSError, ValueError) as exc:
        _check(checks, "build", "incomplete", f"could not prepare Lake build artifacts: {exc}")
        return _finish(report, t0)
    b = _build_modules(project, active_mods, timeout)
    diags = diagnose.parse(b.text, b.timed_out, b.memory_exceeded)
    report["diagnostics"] = diags
    report["build_seconds"] = round(b.seconds, 1)
    if not b.ok:
        cats = diagnose.summarize(diags)
        _check(checks, "build", "fail", "lake build failed: " + (", ".join(f"{k}×{v}" for k, v in cats.items()) or "see raw output"),
               error_categories=cats, raw_tail=b.text[-4000:] if not diags else None)
        for cid in ("kernel_sorry", "axioms", "statement_integrity", "kernel_replay"):
            _check(checks, cid, "skip", "not run because the build failed")
        return _finish(report, t0)
    scope_note = f" (scoped to {len(active_mods)}/{len(mods)} module(s))" if scoped else ""
    _check(checks, "build", "pass",
           f"{'clean' if clean else 'incremental'} `lake build` of {len(active_mods)} module(s){scope_note} succeeded in {b.seconds:.1f}s")

    # 3-5. kernel-level facts ---------------------------------------------------------------------
    env = dump_environment(project, list(active_mods), targets, timeout)
    if not env["ok"]:
        report["diagnostics"] += diagnose.parse(env["output"], env["timed_out"], env.get("memory_exceeded", False))
        for cid in ("kernel_sorry", "axioms", "statement_integrity"):
            _check(checks, cid, "fail", "could not read the Lean environment", raw_tail=env["output"][-3000:])
        return _finish(report, t0)
    consts = env["constants"]
    by_name = {c["name"]: c for c in consts}
    if scoped and any(t not in by_name for t in targets):
        # Static scoping missed a target (e.g. macro-generated or non-matching namespace): fall back to full project.
        return _audit_project(project, targets, use_lock=use_lock, targets_only=targets_only,
                              clean=clean, timeout=timeout, _force_full=True)
    lock = load_lock(project) if use_lock else {"targets": {}}
    report["dependencies"] = _dependency_graph(consts)

    tinfo = []
    for t in targets:
        c = by_name.get(t)
        entry = {"name": t, "exists": c is not None, "raw_print_axioms": env["raw_axioms"].get(t, "")}
        if c:
            fp = fingerprint(t, by_name)
            entry.update(fp, kind=c["kind"], module=c["module"], axioms=sorted(c["axioms"]),
                         nonstandard_axioms=sorted(a for a in c["axioms"] if a not in STANDARD_AXIOMS),
                         fingerprint_v1=fingerprint(t, by_name, 1)["fingerprint"])
        locked = lock["targets"].get(t)
        if locked:
            lock_ver = stored_fingerprint_version(locked)
            matches = c is not None and fingerprint_matches(locked, entry)
            entry.update(locked_fingerprint=locked["fingerprint"], locked_fingerprint_version=lock_ver,
                         locked_statement=locked["statement"], lock_matched=matches)
            if lock_ver == 1:
                entry["legacy_lock_matched"] = matches
        tinfo.append(entry)
    report["targets"] = tinfo

    visible = [c for c in consts if not c["internal"] and c["kind"] in ("theorem", "def", "opaque")]
    sorry_all = sorted(c["name"] for c in visible if "sorryAx" in c["axioms"])
    sorry_targets = [e["name"] for e in tinfo if e["exists"] and "sorryAx" in e["axioms"]]
    if sorry_targets:
        _check(checks, "kernel_sorry", "fail", "target(s) depend on sorryAx: " + ", ".join(sorry_targets), declarations=sorry_all)
    elif sorry_all and not targets_only:
        _check(checks, "kernel_sorry", "fail", f"{len(sorry_all)} project declaration(s) depend on sorryAx: " + ", ".join(sorry_all[:8]),
               declarations=sorry_all)
    else:
        _check(checks, "kernel_sorry", "pass", "no audited declaration depends on sorryAx"
               + (f" ({len(sorry_all)} unfinished declaration(s) elsewhere ignored: --targets-only)" if sorry_all else ""),
               declarations=sorry_all)

    project_axioms = sorted(c["name"] for c in consts if c["kind"] == "axiom")
    bad = {e["name"]: [a for a in e["nonstandard_axioms"] if a != "sorryAx"] for e in tinfo if e["exists"]}
    bad = {k: v for k, v in bad.items() if v}
    if bad:
        _check(checks, "axioms", "fail", "non-standard axioms used: " + "; ".join(f"{k} ← {', '.join(v)}" for k, v in bad.items()),
               project_axioms=project_axioms)
    elif project_axioms and not targets_only:
        _check(checks, "axioms", "fail", "the project declares custom axiom(s): " + ", ".join(project_axioms), project_axioms=project_axioms)
    else:
        _check(checks, "axioms", "pass", "only standard axioms (propext, Classical.choice, Quot.sound) are used", project_axioms=project_axioms)

    problems = []
    for e in tinfo:
        if not e["exists"]:
            problems.append(f"{e['name']}: no such declaration in the project")
        elif e["kind"] != "theorem":
            problems.append(f"{e['name']}: is a {e['kind']}, not a theorem")
        elif use_lock is True and "locked_fingerprint" not in e:
            problems.append(f"{e['name']}: statement was never locked (run `qed lock -t {e['name']}` on the agreed statement)")
        elif e.get("lock_matched") is False:
            problems.append(f"{e['name']}: statement differs from the locked one")
    legacy = [e["name"] for e in tinfo if e.get("legacy_lock_matched")]
    legacy_note = f"; verified legacy v1 lock for {', '.join(legacy)} (upgrade with `qed lock --migrate`)" if legacy else ""
    if not targets:
        _check(checks, "statement_integrity", "fail", "no target theorem given (use --theorem NAME)")
    elif problems:
        _check(checks, "statement_integrity", "fail", "; ".join(problems) + legacy_note)
    else:
        _check(checks, "statement_integrity", "pass",
               "targets are theorems" + (" and match their locked statements" if use_lock is True else
                                        " (locked ones match their locks)" if use_lock else " (lock check disabled: --no-lock)") + legacy_note)

    # 6. independent kernel replay ---------------------------------------------------------------
    # One module per invocation: a rejection is a failure, a crash of the checker itself is
    # reported as such (it is evidence about the tool, not about the proof).
    relevant = _import_closure({e["module"] for e in tinfo if e["exists"]}, mods) if targets_only else None
    with_decls = sorted({c["module"] for c in consts if not relevant or c["module"] in relevant})
    passed, crashed, timed_out, memory_exceeded = [], [], [], []
    rejected, missing = {}, False
    replay_rss_cap = single_lean_rss_budget_mb()
    for m in with_decls:
        olean = lean_dir.joinpath(*m.split(".")).with_suffix(".olean")
        if not olean.is_file():
            rejected[m] = f"missing compiled module at {olean}"
            continue
        # Lake sets LEAN_PATH from the same package configuration for leanchecker.
        rp = run(["lake", "env", "leanchecker", m], cwd=project, timeout=timeout, max_rss_mb=replay_rss_cap)
        if rp.ok:
            passed.append(m)
        elif rp.timed_out:
            timed_out.append(m)
        elif rp.memory_exceeded:
            memory_exceeded.append(m)
        elif rp.rc == 127 or _MISSING_LEANCHECKER.search(rp.text):
            missing = True
            break
        elif rp.rc < 0 or rp.rc >= 128:
            crashed.append(m)
        else:
            rejected[m] = rp.text[-1500:]
    outcomes = dict(passed=passed, crashed=crashed, timed_out=timed_out, memory_exceeded=memory_exceeded)
    if rejected:
        _check(checks, "kernel_replay", "fail", "leanchecker rejected: " + ", ".join(sorted(rejected)),
               raw_tail=rejected, **outcomes)
    elif not with_decls:
        _check(checks, "kernel_replay", "skip", "no modules with declarations to replay")
    elif missing:
        _check(checks, "kernel_replay", "incomplete",
               "leanchecker is not available in this toolchain; independent kernel replay incomplete",
               reason="tool_unavailable", **outcomes)
    elif timed_out or memory_exceeded or crashed:
        details = [f"leanchecker replayed {len(passed)} module(s)"]
        for label, modules in (("timed out", timed_out), ("exceeded memory", memory_exceeded), ("crashed", crashed)):
            if modules:
                details.append(f"{label} on {', '.join(modules)}")
        _check(checks, "kernel_replay", "incomplete", "; ".join(details),
               reason="resource_limit" if timed_out or memory_exceeded else "crashed", **outcomes)
    else:
        _check(checks, "kernel_replay", "pass", f"leanchecker replayed {len(passed)} module(s) in a fresh kernel",
               passed=passed, crashed=crashed)

    if targets_only:
        # Judge the textual scan only on modules the targets actually live in or import.
        scan = checks[0]
        errs = [x for x in scan["findings"] if x["severity"] == "error" and x["module"] in relevant]
        scan["status"] = "fail" if errs else "pass"
        scan["summary"] = (f"{len(errs)} forbidden construct(s) in the targets' modules" if errs else
                           f"{len(relevant)} module(s) in the targets' import closure are clean")
        scan["findings"] = [x for x in scan["findings"] if x["module"] in relevant]
    return _finish(report, t0)


def _import_closure(start: set, mods: dict) -> set:
    seen, todo = set(), list(start)
    while todo:
        m = todo.pop()
        if m in seen or m not in mods:
            continue
        seen.add(m)
        for line in lexer.strip_comments_and_strings(mods[m].read_text(errors="replace")).splitlines():
            mm = re.match(r"\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.«»']+)", line)
            if mm:
                todo.append(mm.group(1))
    return seen


def _dependency_graph(consts: list[dict]) -> dict:
    """theorem/def -> project theorems/defs it uses, with compiler-generated helpers collapsed."""
    by_name = {c["name"]: c for c in consts}

    def direct(c):
        return set(c["type_deps"]) | set(c["value_deps"])

    graph = {}
    for c in consts:
        if c["internal"] or c["kind"] not in ("theorem", "def", "opaque", "axiom"):
            continue
        out, seen, todo = set(), set(), list(direct(c))
        while todo:
            n = todo.pop()
            if n in seen or n == c["name"] or n not in by_name:
                continue
            seen.add(n)
            d = by_name[n]
            if d["internal"] or d["kind"] in ("constructor", "recursor"):
                todo.extend(direct(d) | set(d["extra_deps"]))
            elif d["kind"] in ("theorem", "def", "opaque", "axiom", "inductive"):
                out.add(n)
        graph[c["name"]] = {"kind": c["kind"], "module": c["module"], "statement": c["pp"],
                            "axioms": sorted(c["axioms"]), "uses": sorted(out)}
    return graph


def _finish(report: dict, t0: float) -> dict:
    statuses = {c["status"] for c in report["checks"]}
    if not statuses or "fail" in statuses:
        report["verdict"] = "REJECTED"
    elif "incomplete" in statuses:
        report["verdict"] = "INCOMPLETE"
    else:
        report["verdict"] = "ACCEPTED"
    report["ok"] = report["verdict"] == "ACCEPTED"
    report["seconds"] = round(time.time() - t0, 1)
    report["timestamp"] = time.strftime("%Y-%m-%dT%H:%M:%S%z")
    return report


# ----------------------------------------------------------------------------- rendering

def render_diagnostics(diags: list[dict], limit: int = 12) -> str:
    lines = []
    shown = [d for d in diags if d["severity"] == "error"] or [d for d in diags if d["severity"] == "warning"]
    for d in shown[:limit]:
        loc = f"{d['file']}:{d['line']}:{d['col']}" if d.get("file") else "(build)"
        first, *rest = d["message"].splitlines() or [""]
        lines.append(f"  [{d['category']}] {loc}: {first}")
        lines += [f"      {x}" for x in rest[:8]]
        if len(rest) > 8:
            lines.append(f"      … ({len(rest) - 8} more lines)")
    if len(shown) > limit:
        lines.append(f"  … {len(shown) - limit} more")
    cats = sorted({d["category"] for d in shown if d.get("hint")})
    for c in cats:
        lines.append(f"  hint[{c}]: {diagnose.CATEGORIES[c]}")
    return "\n".join(lines)


def render_text(report: dict) -> str:
    mark = {"pass": "✓", "fail": "✗", "incomplete": "?", "skip": "-"}
    out = [f"QED audit — {report['verdict']}  ({report['project']}, {report.get('lean_toolchain') or 'unknown toolchain'}, {report['seconds']}s)"]
    for c in report["checks"]:
        out.append(f"  {mark[c['status']]} {c['id']:<20} {c['summary']}")
        for f in [x for x in c.get("findings", []) if x["severity"] == "error"][:10]:
            out.append(f"      {f['file']}:{f['line']}:{f['col']}  {f['rule']}: {f['text']}")
    warn = [f for c in report["checks"] for f in c.get("findings", []) if f["severity"] == "warning"]
    if warn:
        out.append(f"  ! {len(warn)} construct(s) need human review: " + ", ".join(sorted({f'{w["rule"]} ({w["file"]}:{w["line"]})' for w in warn}))[:300])
    if any(d["severity"] == "error" for d in report["diagnostics"]):
        out.append("Compiler diagnostics:")
        out.append(render_diagnostics(report["diagnostics"]))
    for t in report["targets"]:
        out.append(f"Target {t['name']}:")
        if not t["exists"]:
            out.append("  (not found)")
            continue
        out.append(f"  kind:        {t['kind']}")
        out.append(f"  statement:   {' '.join(t['statement'].split())}")
        if t.get("lock_matched") is False:
            out.append(f"  LOCKED AS:   {' '.join(t['locked_statement'].split())}")
        out.append(f"  axioms:      {', '.join(t['axioms']) or '(none)'}")
        out.append(f"  fingerprint: {t['fingerprint']}")
    return "\n".join(out)


def render_markdown(report: dict) -> str:
    mark = {"pass": "PASS", "fail": "**FAIL**", "incomplete": "**INCOMPLETE**", "skip": "skipped"}
    md = [f"# QED audit report — {report['verdict']}", "",
          f"- Project: `{report['project']}`", f"- Lean toolchain: `{report.get('lean_toolchain')}`",
          f"- Mathlib: `{report.get('mathlib')}`", f"- Time: {report['timestamp']} ({report['seconds']}s)", "",
          "| Check | Result | Details |", "| --- | --- | --- |"]
    for c in report["checks"]:
        md.append(f"| `{c['id']}` | {mark[c['status']]} | {c['summary'].replace('|', '/')} |")
    for t in report["targets"]:
        md += ["", f"## Target `{t['name']}`", ""]
        if not t["exists"]:
            md.append("Not found in the project.")
            continue
        md += [f"- Kind: {t['kind']}", f"- Module: `{t['module']}`"]
        if t.get("locked_fingerprint") and t.get("locked_fingerprint_version") != t.get("fingerprint_version"):
            md.append(f"- Statement fingerprint (v{t['fingerprint_version']}): `{t['fingerprint']}`")
            if t.get("fingerprint_v1"):
                md.append(f"- Statement fingerprint (v1): `{t['fingerprint_v1']}`")
            md.append(f"- Locked fingerprint (v{t['locked_fingerprint_version']}): `{t['locked_fingerprint']}`")
        else:
            md += [f"- Statement fingerprint: `{t['fingerprint']}`",
                   f"- Locked fingerprint: `{t.get('locked_fingerprint', 'n/a')}`"]
        md += ["", "```lean", t["statement"], "```", "",
               "Raw `#print axioms` output:", "", "```", t["raw_print_axioms"], "```"]
    errs = [d for d in report["diagnostics"] if d["severity"] == "error"]
    if errs:
        md += ["", "## Compiler diagnostics", ""]
        for d in errs[:30]:
            md.append(f"- `{d['category']}` {d.get('file')}:{d.get('line')}: {d['message'].splitlines()[0] if d['message'] else ''}")
    return "\n".join(md) + "\n"


def write_reports(report: dict, out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "audit.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    (out_dir / "audit.md").write_text(render_markdown(report))


def cmd_audit(args) -> int:
    project = Path(args.project).resolve() if args.project else paths.find_lean_project()
    if not project or not (project / "lakefile.toml").exists() and not (project / "lakefile.lean").exists():
        print("qed audit: no Lake project found (use --project DIR)")
        return 2
    targets = list(args.theorem)
    if not targets and not args.no_lock:
        targets = list(load_lock(project)["targets"])
    report = audit_project(project, targets, use_lock=not args.no_lock, targets_only=args.targets_only,
                           clean=not args.no_clean, timeout=args.timeout)
    if args.report_dir:
        write_reports(report, Path(args.report_dir))
    print(json.dumps(report, indent=2, ensure_ascii=False) if args.json else render_text(report))
    return {"ACCEPTED": 0, "REJECTED": 1, "INCOMPLETE": 2}[report["verdict"]]
