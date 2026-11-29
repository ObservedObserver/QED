"""Normalize raw Lean/Lake output into structured, categorized diagnostics.

Each diagnostic gets a `category` from a small closed vocabulary plus a `hint`
telling an agent what to do next, so that it does not have to re-read hundreds
of lines of compiler output.
"""

from __future__ import annotations

import re

CATEGORIES = {
    "missing_import": "A module or package could not be found. Check the import path with `qed search <keyword>` "
                      "(the `module` field is the import path); if the module exists but has no cached build, run "
                      "`lake exe cache get <Module>` in the shared project.",
    "unknown_identifier": "A name does not exist (often a hallucinated or renamed Mathlib lemma). Run "
                          "`qed search <keywords>` or `qed search --check <Name>`; do not guess again.",
    "type_mismatch": "A term has the wrong type (casts ℕ/ℤ/ℝ, implicit arguments, argument order). Inspect the expected "
                     "vs. actual types in the message; use `qed search --check` to see the real signature.",
    "instance_failed": "Typeclass resolution failed. A hypothesis/instance (Fintype, DecidableEq, Nonempty, field vs ring) "
                       "is missing or the statement is over the wrong structure.",
    "tactic_failed": "A tactic could not close the goal. Break the step into smaller `have`s, supply the missing facts "
                     "explicitly, or try a different tactic; re-check the claim with `qed falsify` if it keeps failing.",
    "syntax_error": "The file does not parse. Fix the syntax at the reported position before anything else "
                    "(later errors are usually consequences).",
    "timeout": "Elaboration ran out of time/heartbeats/recursion. Split the proof, avoid huge `decide`/`simp` calls, "
               "and prefer explicit lemmas over brute-force automation.",
    "sorry": "A declaration still depends on `sorry`. It is unproven; finish it or record it as open in record.md.",
    "other": "Unclassified compiler message. Read the raw text.",
}

# Order matters: first match wins.
_PATTERNS = [
    ("timeout", r"deterministic\) timeout|maximum number of heartbeats|maximum recursion depth|"
                r"stack overflow|excessive memory|memory_exception|exceeded budget|out of memory|timed out"),
    ("missing_import", r"unknown module prefix|unknown package|object file '.*' of module .* does not exist|"
                       r"no such file or directory|bad import|bad imports|could not resolve.*import|unknown target|"
                       r"file .* not found in the|missing manifest"),
    ("syntax_error", r"unexpected token|unexpected end of input|expected (term|command|token|'|identifier|no space)|"
                     r"unterminated comment|parse error|unexpected identifier|invalid 'import' command"),
    ("unknown_identifier", r"[Uu]nknown identifier|[Uu]nknown constant|[Uu]nknown namespace|unknown declaration|"
                           r"[Uu]nknown attribute|[Uu]nknown tactic|is not a field of structure|"
                           r"[Ii]nvalid field|does not contain|unknown universe|[Uu]nknown option|ambiguous, possible interpretations"),
    ("instance_failed", r"failed to synthesize|typeclass instance problem is stuck|failed to find instance"),
    ("type_mismatch", r"[Tt]ype mismatch|[Aa]pplication type mismatch|has type\b.*\bbut is expected to have type|"
                      r"motive is not type correct|function expected|type expected|argument .* has type|"
                      r"[Tt]ypes? of .* do not match|universe level mismatch|numerals are polymorphic|failed to elaborate"),
    ("tactic_failed", r"unsolved goals|linarith failed|nlinarith failed|omega could not|`?simp`? made no progress|made no progress|"
                      r"proved that the proposition.*is false|"
                      r"failed to prove|decide failed|[Tt]actic .* failed|ring failed|ring_nf failed|norm_num failed|"
                      r"positivity failed|aesop: failed|exact\? could not|rewrite failed|did not find (an )?instance of the pattern|"
                      r"[Dd]id not find an occurrence|motive is not|no goals( to be proved)?|goals accomplished.*error|"
                      r"The rfl tactic failed|apply.* failed|could not unify|cases failed|induction failed|"
                      r"`?(grind|simp|decide|rfl|exact|constructor|field_simp|gcongr|bound)`? failed|"
                      r"Tactic `.*` (failed|could not)|failed to reduce to true|contradiction failed|assumption failed|"
                      r"introN? failed|no applicable|fail to show|Could not"),
    ("sorry", r"declaration uses [`']sorry[`']"),
]
_COMPILED = [(c, re.compile(p, re.S)) for c, p in _PATTERNS]

# Lean prints `path:line:col: severity: msg`; Lake re-prints it as `severity: path:line:col: msg`.
_LEAN_HEADER = re.compile(r"^(?P<file>[^\s:][^:\n]*\.lean):(?P<line>\d+):(?P<col>\d+):\s*"
                          r"(?P<sev>error|warning|info)(?:\([^)]*\))?:\s?(?P<msg>.*)$")
_LAKE_HEADER = re.compile(r"^(?P<sev>error|warning|info):\s+(?P<file>[^\s:][^:\n]*\.lean):(?P<line>\d+):(?P<col>\d+):\s?(?P<msg>.*)$")
_LAKE_NOISE = re.compile(r"^(✔|✖|⚠|ℹ|\[\d+/\d+\]|Build completed|Some required|error: Lean exited|info: |trace: |Some builds|error: build failed)")


def classify(message: str) -> str:
    for cat, rx in _COMPILED:
        if rx.search(message):
            return cat
    return "other"


def parse(output: str, timed_out: bool = False, memory_exceeded: bool = False) -> list[dict]:
    diags: list[dict] = []
    cur = None
    for raw in output.splitlines():
        m = _LAKE_HEADER.match(raw) or _LEAN_HEADER.match(raw)
        if m:
            cur = {"file": m["file"], "line": int(m["line"]), "col": int(m["col"]), "severity": m["sev"],
                   "message": m["msg"]}
            diags.append(cur)
        elif cur is not None and not _LAKE_NOISE.match(raw):
            cur["message"] += "\n" + raw
        else:
            cur = None
            low = raw.lower()
            if raw.startswith("error:") and not _LAKE_NOISE.match(raw) and "build failed" not in low:
                diags.append({"file": None, "line": None, "col": None, "severity": "error", "message": raw[6:].strip()})
            elif "memory_exception" in low or "excessive memory consumption" in low or "exceeded budget" in low:
                diags.append({"file": None, "line": None, "col": None, "severity": "error", "message": raw.strip()})
    seen, out = set(), []
    for d in diags:
        d["message"] = d["message"].strip()
        key = (d["file"], d["line"], d["col"], d["message"])
        if key in seen:
            continue
        seen.add(key)
        if d["severity"] == "error" or "sorry" in d["message"]:
            d["category"] = classify(d["message"])
        else:
            d["category"] = "other"
        if d["severity"] != "info":
            d["hint"] = CATEGORIES[d["category"]]
        out.append(d)
    if memory_exceeded and not any("memory" in d["message"].lower() for d in out):
        out.insert(0, {"file": None, "line": None, "col": None, "severity": "error", "category": "timeout",
                       "message": "build exceeded the QED resident-memory budget and was killed (override with QED_MAX_RSS_MB)",
                       "hint": CATEGORIES["timeout"]})
    if timed_out:
        out.insert(0, {"file": None, "line": None, "col": None, "severity": "error", "category": "timeout",
                       "message": "build exceeded the wall-clock timeout and was killed", "hint": CATEGORIES["timeout"]})
    return out


def summarize(diags: list[dict]) -> dict:
    counts: dict = {}
    for d in diags:
        if d["severity"] == "error":
            counts[d["category"]] = counts.get(d["category"], 0) + 1
    return counts
