# The zero-cheating audit

`qed audit` answers one question: *is the locked target theorem actually proved?*
A zero exit code from `lake build` does not answer it — a file containing `sorry`
compiles, and so does a file that proves a different theorem.

## Checks

`qed audit` returns one of three verdicts for an audited project.

| Verdict | Exit code | Meaning |
| --- | --- | --- |
| `ACCEPTED` | 0 | All required checks passed. |
| `REJECTED` | 1 | A check failed. A kernel rejection takes precedence even if replay stops on a later module. |
| `INCOMPLETE` | 2 | No check failed, but `leanchecker` was unavailable, crashed, timed out, or exceeded its memory budget. |

Only `ACCEPTED` sets `ok` to `true` in the JSON report.

| Check | What it establishes | How |
| --- | --- | --- |
| `source_scan` | no escape hatches in project sources | lexer that ignores comments and strings; flags `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `@[implemented_by]`, `@[extern]`, `debug.skipKernelTC` |
| `build` | the project compiles from scratch | deletes the project's own build outputs, then `lake build` of every module (dependencies such as Mathlib stay cached) |
| `kernel_sorry` | nothing audited depends on `sorryAx` | reads the axiom closure of each declaration from the elaborated environment — not from text |
| `axioms` | only `propext`, `Classical.choice`, `Quot.sound` | same axiom closure; also rejects any `axiom` declared in the project |
| `statement_integrity` | the theorem proved is the theorem that was asked | each target must be a `theorem` whose statement fingerprint equals the one recorded by `qed lock` |
| `kernel_replay` | the compiled modules re-check in a fresh kernel | `leanchecker`, one run per module with declarations |

The report (`--json`, or `--report-dir` for `audit.json` + `audit.md`) also contains the
raw `#print axioms` output for every target, source hashes, toolchain and Mathlib revision.

## Statement fingerprints

`qed lock -t Name` is run once, on the agreed statement, while its proof is still `sorry`.
The fingerprint is a SHA-256 over

- the fully elaborated type of the theorem (the kernel expression, not the source text), and
- for every *project* declaration that type depends on, transitively: its kind, its type,
  and — for definitions — its body.

Consequences:

- Changing the proof, adding lemmas, renaming local variables in tactics: fingerprint unchanged.
- Adding a hypothesis, weakening the conclusion, changing a constant: fingerprint changes.
- Leaving the theorem text byte-for-byte identical but redefining a definition it mentions
  (`def IsGood n := True`): fingerprint changes, although the pretty-printed statement is identical.
- Shadowing notation or instances so that the same text elaborates to something else:
  fingerprint changes.

The lock file is `qed-lock.json` in the Lean project. It is tamper-*evident*, not
tamper-proof: an agent with write access can overwrite it. Keep the fingerprint somewhere
the prover does not write (the orchestrator copies it into `problem.md`; in CI, compare
against a committed value), and review `qed-lock.json` diffs like any other change.

New locks and ledger entries record `fingerprint_version: 2`. Version 2 normalizes
bound universe parameter names, so renaming `u` to `v` preserves the fingerprint.
Entries without a version use v1, which hashes the original names. Each entry is
checked only with its recorded algorithm.

Run `qed lock --migrate` to upgrade all existing locks, or add `-t Name` to select a
target. Migration first verifies each old fingerprint. A match preserves `locked_at`
and records the old hash, version, and migration time in `migrated_from`. A mismatch
leaves that entry untouched and returns exit code 1. Historical ledgers can be
verified in place with `qed ledger verify`.

## Modes

- default: strict. Every declaration in the project must be free of `sorry`, and no custom
  axiom may be declared anywhere, even unused.
- `--targets-only`: judge only the targets and the modules in their import closure. Used by
  `qed ledger add` and `qed ledger verify` so that one finished lemma can be cleanly built,
  audited, and replayed in seconds without wiping unrelated build artifacts or being blocked
  by unfinished sibling drafts.
- `--no-lock`: skip the fingerprint comparison (for lemmas that never had a locked statement).
  Never appropriate for the main target.

## Resource safety

`qed audit` and `qed lock` serialize builds per project with a file lock, cap parallel build
batches (`QED_MAX_JOBS`), pass host-scaled Lean heap limits (`-M`), and monitor each subprocess
group with an RSS watchdog (`QED_MAX_RSS_MB`) so runaway kernel reductions cannot exhaust
system RAM. They also inspect imports before building and refuse to compile uncached Mathlib
modules from source.

## Compiler errors

When the build fails, diagnostics are parsed into
`{file, line, col, severity, category, message, hint}` with `category` one of
`missing_import`, `unknown_identifier`, `type_mismatch`, `instance_failed`,
`tactic_failed`, `syntax_error`, `timeout`, `sorry`, `other`. The hint says what to do
next (search for the real name, split the proof, …) so an agent does not need to re-read
raw compiler output.

## What the audit does not do

- It does not judge whether the *locked statement* is a faithful formalization of the
  informal problem. That is a human (or adversarial-verifier) responsibility, which is why
  the statement is locked and shown before proving starts.
- It trusts the Lean kernel, the pinned toolchain, and Mathlib.
- The source scan flags custom elaborators, `run_cmd`, and local notation for human
  review. Independent kernel replay checks the declarations these constructs produce.

## Adversarial tests

`tests/test_audit_adversarial.py` starts from an honest, locked project and applies one
cheat per test; every one must be rejected by the expected check. Run them with
`scripts/test.sh` (about two minutes; needs only the Lean toolchain, not Mathlib).
