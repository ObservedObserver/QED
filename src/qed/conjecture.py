"""Explore conjecture variants, compare published hypotheses, and select a locked target."""

from __future__ import annotations

import json
import re
from datetime import datetime
from pathlib import Path

from . import paths
from .audit import LOCK_NAME
from .evidence import Refused, counterexample, evidence_path, portable_path, read_evidence, read_object
from .proc import file_lock
from .workspace import exclude_claim_in_ledger, write_records


def _valid_fingerprint(value):
    return isinstance(value, str) and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None


def _load(ws):
    path = ws / "conjectures.json"
    if not path.exists():
        return {"version": 1, "conjectures": [], "baselines": []}
    data = read_object(path)
    if (type(data.get("version")) is not int or data["version"] != 1
            or not all(isinstance(data.get(key), list) for key in ("conjectures", "baselines"))):
        raise ValueError("invalid conjectures.json schema (expected version 1)")
    # add only permits existing parents. Check that invariant before walking a
    # saved tree, so corrupt IDs or cycles cannot hide variants or loop forever.
    seen = set()
    for entry in data["conjectures"]:
        _check_id(entry["id"])
        if entry["id"] in seen or (entry["parent"] is not None and entry["parent"] not in seen):
            raise ValueError(f"invalid variant tree at {entry['id']!r}")
        seen.add(entry["id"])
        status = entry.get("status")
        if status not in ("open", "testing", "parked", "refuted", "promoted"):
            raise ValueError(f"{entry['id']}: invalid status {status!r}")
        if status == "refuted":
            if not isinstance(entry.get("refutation"), dict) or not entry["refutation"]:
                raise ValueError(f"{entry['id']}: refuted variant needs a refutation")
        elif "refutation" in entry:
            raise ValueError(f"{entry['id']}: recorded refutation requires refuted status")
        if status == "promoted":
            theorem = entry.get("promoted_theorem")
            if not (isinstance(theorem, str) and theorem.strip() and _valid_fingerprint(entry.get("lock_fingerprint"))):
                raise ValueError(f"{entry['id']}: promoted variant needs a theorem and valid lock fingerprint")
    return data


def _check_id(value):
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]{0,63}", value):
        raise ValueError(f"invalid ID {value!r}")


def _new_id(value, entries):
    _check_id(value)
    if any(entry["id"] == value for entry in entries):
        raise ValueError(f"duplicate ID {value!r}")
    return value


def _text(value, option):
    if not value.strip():
        raise ValueError(f"{option} requires non-empty text")
    return value.strip()


def _variant(data, name):
    _check_id(name)
    for entry in data["conjectures"]:
        if entry["id"] == name:
            return entry
    raise ValueError(f"unknown conjecture ID {name!r}")


def _add(data, args):
    if args.parent is not None:
        _variant(data, args.parent)
    entry = {"id": _new_id(args.id, data["conjectures"]), "statement": _text(args.statement, "--statement"),
             "parent": args.parent, "change": args.change, "quantifiers": args.quantifiers,
             "domain": args.domain, "note": args.note, "status": "open"}
    data["conjectures"].append(entry)
    return entry


def _baseline(data, args):
    for name in args.conjecture:
        _variant(data, name)
    baselines = data["baselines"]
    name = args.id
    if name is None:
        numbers = (re.fullmatch(r"B([0-9]+)", entry["id"]) for entry in baselines)
        name = f"B{1 + max((int(m[1]) for m in numbers if m), default=0)}"
    entry = {"id": _new_id(name, baselines), "ref": _text(args.ref, "--ref"),
             "theorem_label": _text(args.theorem_label, "--theorem-label"),
             "hypotheses": _text(args.hypotheses, "--hypotheses"), "diff": args.diff,
             "conjectures": args.conjecture, "expert_checks": args.expert_check, "note": args.note}
    baselines.append(entry)
    return entry


def _reference(ws, path, log):
    ref = {"evidence": portable_path(ws, path)}
    ref.update((key, log[key]) for key in ("checked", "scope") if key in log)
    repro = log.get("reproducibility", {})
    if not isinstance(repro, dict):
        raise Refused(f"{path.name}: invalid reproducibility record")
    if "scope" not in ref and "scope" in repro:
        ref["scope"] = repro["scope"]
    if "script_sha256" in repro:
        ref["script_sha256"] = repro["script_sha256"]
    snapshot = repro.get("snapshot_script")
    if snapshot is not None:
        if not isinstance(snapshot, str) or not snapshot:
            raise Refused(f"{path.name}: invalid snapshot_script")
        # M1 workspace logs use the workspace root, standalone report.json uses its directory.
        base = ws if path.is_relative_to(ws) else path.parent.parent
        if path.name == "report.json":
            base = path.parent
        ref["snapshot_script"] = portable_path(ws, (base / snapshot).resolve())
    return ref


def _smaller_scope(ws, raw):
    path = evidence_path(ws, raw)
    log = read_evidence(path)
    checked = log.get("checked")
    repro = log.get("reproducibility")
    errors, undefined = log.get("errors"), log.get("undefined")
    exhaustive = log.get("exhausted") is True
    if "reproducibility" in log or log.get("schema_version") == 2:
        exhaustive = exhaustive and isinstance(repro, dict) and repro.get("exhaustive") is True
    clean = (isinstance(errors, list) and len(errors) == 0
             and isinstance(undefined, list) and len(undefined) == 0 and log.get("counterexamples", []) == [])
    counted = type(checked) is int and checked >= 1
    if not (log.get("verdict") == "no_counterexample" and exhaustive and counted and clean):
        raise Refused(f"{path.name}: minimality requires an exhaustive no_counterexample log "
                      "with at least one checked case, no errors and no undefined cases")
    return _reference(ws, path, log)


def _refute(ws, entry, args):
    if args.minimal and not args.minimal_evidence:
        raise Refused("claiming minimality requires at least one --minimal-evidence log covering smaller cases exhaustively")
    smaller = [_smaller_scope(ws, raw) for raw in args.minimal_evidence]
    path = evidence_path(ws, args.evidence)
    log = read_evidence(path)
    witness = counterexample(path, log)
    entry.update(status="refuted", refutation=dict(_reference(ws, path, log), counterexample=witness,
                                                   witness_summary=args.witness_summary),
                 minimality={"claimed": args.minimal, "evidence": smaller})
    return path, log


def _promote(ws, entry, args):
    if entry["status"] == "refuted":
        raise Refused(f"{entry['id']} has a recorded counterexample")
    project = Path(args.project).resolve() if args.project else ws / "lean"
    try:
        targets = read_object(project / LOCK_NAME).get("targets")
    except (OSError, ValueError) as exc:
        raise Refused(f"cannot read {LOCK_NAME}: {exc}") from exc
    if not isinstance(targets, dict):
        raise Refused(f"{LOCK_NAME}: targets must be an object")
    if not args.theorem.strip() or args.theorem not in targets:
        raise Refused(f"{args.theorem} is not locked in qed-lock.json; run qed lock -t {args.theorem} first")
    target = targets[args.theorem]
    if not isinstance(target, dict) or not _valid_fingerprint(target.get("fingerprint")):
        raise Refused(f"{args.theorem} has no valid lock fingerprint")
    entry.update(status="promoted", promoted_theorem=args.theorem, lock_fingerprint=target["fingerprint"],
                 promoted_at=datetime.now().astimezone().isoformat())


def _tree(entries):
    children = {}
    for entry in entries:
        children.setdefault(entry["parent"], []).append(entry)
    stack = [(entry, 0) for entry in reversed(children.get(None, []))]
    while stack:
        entry, depth = stack.pop()
        yield entry, depth
        stack.extend((child, depth + 1) for child in reversed(children.get(entry["id"], [])))


def _reference_text(ref):
    fields = [f"`{ref['evidence']}`"]
    for key in ("scope", "checked", "snapshot_script", "script_sha256"):
        if ref.get(key) is not None:
            fields.append(f"{key} `{ref[key]}`")
    return ", ".join(fields)


def _render(data, *, flat=False):
    lines = ["# Conjecture variants", ""]
    entries = data["conjectures"]
    if not entries:
        lines.append("No conjectures recorded.")
    ordered = ((e, 0) for e in entries) if flat else _tree(entries)
    for entry, depth in ordered:
        indent = "  " * depth
        lines.append(f"{indent}- **{entry['id']}** [{entry['status']}] {entry['statement']}")
        details = [f"{k.capitalize()}: {entry[k]}" for k in ("change", "quantifiers", "domain", "note") if entry[k]]
        if flat and entry["parent"]:
            details.insert(0, f"Parent: {entry['parent']}")
        if "refutation" in entry:
            ref = entry["refutation"]
            details.append(f"Witness: `{json.dumps(ref['counterexample'], ensure_ascii=False)}` {ref['witness_summary']}".rstrip())
            details.append("Evidence: " + _reference_text(ref))
            if entry["minimality"]["claimed"]:
                details.append("Minimal over the recorded smaller scopes.")
            details.extend("Smaller scope: " + _reference_text(r) for r in entry["minimality"]["evidence"])
        if "promoted_theorem" in entry:
            details.append(f"Locked theorem: `{entry['promoted_theorem']}` (`{entry['lock_fingerprint']}`)")
        lines.extend(f"{indent}  - {detail}" for detail in details)
    lines += ["", "## Literature baselines & hypothesis diffs", ""]
    if not data["baselines"]:
        lines.append("No baselines recorded.")
    for card in data["baselines"]:
        lines += [f"### {card['id']} · {card['ref']} · {card['theorem_label']}", "",
                  f"**Hypotheses** {card['hypotheses']}", ""]
        if card["diff"]:
            lines += [f"**Diff** {card['diff']}", ""]
        if card["conjectures"]:
            lines += ["**Conjectures** " + ", ".join(card["conjectures"]), ""]
        if card["expert_checks"]:
            lines += ["**Expert checks**", ""] + ["- [ ] " + check for check in card["expert_checks"]] + [""]
        if card["note"]:
            lines += [card["note"], ""]
    return "\n".join(lines).rstrip() + "\n"


def _run(ws, args):
    data = _load(ws)
    if args.action == "list":
        if args.status:
            data["conjectures"] = [e for e in data["conjectures"] if e["status"] == args.status]
            ids = {e["id"] for e in data["conjectures"]}
            data["baselines"] = [b for b in data["baselines"] if ids.intersection(b["conjectures"])]
        print(json.dumps(data, indent=2, ensure_ascii=False) if args.json else _render(data, flat=bool(args.status)).rstrip())
        return 0

    warning = None
    if args.action == "baseline":
        entry = _baseline(data, args)
    elif args.action == "add":
        entry = _add(data, args)
    else:
        entry = _variant(data, args.id)
        if args.action == "status":
            if entry["status"] in ("promoted", "refuted"):
                raise Refused(f"{args.id} is {entry['status']}")
            entry["status"] = args.state
            if args.note is not None:
                entry["note"] = args.note
        elif args.action == "promote":
            _promote(ws, entry, args)
        else:
            path, log = _refute(ws, entry, args)
            if "promoted_theorem" in entry:
                warning = (f"Counterexample recorded for locked theorem {entry['promoted_theorem']}. "
                           "Review the witness and consult the user before modifying qed-lock.json.")

    records = {ws / "conjectures.json": json.dumps(data, indent=2, ensure_ascii=False, allow_nan=False) + "\n",
               ws / "conjectures.md": _render(data)}
    if args.action == "refute" and args.exclude:
        exclude_claim_in_ledger(ws, entry["statement"], path, log=log, records=records)
    else:
        write_records(records)
    if args.json:
        result = {"ok": True, "baseline" if args.action == "baseline" else "conjecture": entry}
        if warning:
            result["warning"] = warning
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        print(f"{entry['id']}  {entry.get('status', 'baseline recorded')}")
        if warning:
            print(f"WARNING: {warning}")
    return 0


def cmd_conjecture(args) -> int:
    ws = Path(args.workspace).resolve() if args.workspace else paths.find_workspace()
    try:
        if not ws or not ws.is_dir():
            raise ValueError("no .math-research workspace found (run qed init)")
        with file_lock(ws / ".conjectures.lock"):
            return _run(ws, args)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        refused = isinstance(exc, Refused)
        message = f"REFUSED: {exc}" if refused else f"qed conjecture: {exc}"
        print(json.dumps({"ok": False, "error": message}) if args.json else message)
        return 1 if refused else 2
