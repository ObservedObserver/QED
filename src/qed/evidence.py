"""Read workspace records and validate falsify evidence shared by both ledgers."""

from __future__ import annotations

import json
import math
from pathlib import Path


class Refused(ValueError):
    """The requested change would record a claim without its required evidence."""


def _unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def _reject_non_finite(token):
    raise ValueError(f"non-finite JSON number: {token}")


def _finite_float(token):
    value = float(token)
    if not math.isfinite(value):
        _reject_non_finite(token)
    return value


def read_object(path: Path) -> dict:
    if not path.is_file():
        raise ValueError(f"{path.name}: expected a regular JSON file")
    try:
        data = json.loads(path.read_bytes(), object_pairs_hook=_unique_keys,
                          parse_constant=_reject_non_finite, parse_float=_finite_float)
    except RecursionError as exc:
        raise ValueError(f"{path.name}: JSON nesting is too deep") from exc
    if not isinstance(data, dict):
        raise ValueError(f"{path.name}: expected a JSON object")
    return data


def evidence_path(ws: Path, raw: str) -> Path:
    path = Path(raw)
    try:
        if not path.is_absolute() and not path.exists():
            path = ws / path
        return path.resolve()
    except (OSError, RuntimeError, ValueError) as exc:
        raise Refused(f"invalid evidence path {raw!r}: {exc}") from exc


def portable_path(ws: Path, path: Path) -> str:
    return (path.relative_to(ws) if path.is_relative_to(ws) else path).as_posix()


def read_evidence(path: Path) -> dict:
    try:
        log = read_object(path)
        version = log.get("schema_version", 1)
        if type(version) is not int or version not in (1, 2):
            raise ValueError(f"invalid falsify schema version {version!r}")
        return log
    except (OSError, ValueError) as exc:
        raise Refused(f"cannot read evidence {path.name}: {exc}") from exc


def counterexample(path: Path, log: dict):
    # Legacy falsify logs predate the errors field. Preserve their clean witnesses.
    errors = log.get("errors", None if log.get("schema_version") == 2 or "reproducibility" in log else [])
    witnesses = log.get("counterexamples")
    if "undefined" in log and not isinstance(log["undefined"], list):
        raise Refused(f"{path.name}: undefined must be a list")
    if (log.get("verdict") == "counterexample_found" and isinstance(errors, list) and len(errors) == 0
            and isinstance(witnesses, list)):
        for witness in witnesses:
            if not (isinstance(witness, dict) and "_error" in witness):
                return witness
    raise Refused(f"{path.name} must report counterexample_found with a clean counterexample and no errors")
