# The zero-cheating audit

`qed audit` answers one question: *is the locked target theorem actually proved?*
A zero exit code from `lake build` does not answer it — a file containing `sorry`
compiles, and so does a file that proves a different theorem.

## Checks

A project is `ACCEPTED` only if no check fails.

| Check | What it establishes | How |
| --- | --- | --- |
| `source_scan` | no escape hatches in project sources | lexer that ignores comments and strings; flags `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `@[implemented_by]`, `@[extern]`, `debug.skipKernelTC` |
| `build` | the project compiles from scratch | deletes the project's own build outputs, then `lake build` of every module (dependencies such as Mathlib stay cached) |
| `kernel_sorry` | nothing audited depends on `sorryAx` | reads the axiom closure of each declaration from the elaborated environment — not from text |
| `axioms` | only `propext`, `Classical.choice`, `Quot.sound` | same axiom closure; also rejects any `axiom` declared in the project |
| `statement_integrity` | the theorem proved is the theorem that was asked | each target must be a `theorem` whose statement fingerprint equals the one recorded by `qed lock` |
| `kernel_replay` | the compiled modules re-check in a fresh kernel | `leanchecker`, one module per run, when the toolchain ships it |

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
- Custom elaborators, `run_cmd` and local notation are reported as warnings for human
  review rather than rejected; `kernel_replay` is the defence against environment
  manipulation, and it is skipped (and reported as skipped) if the checker is unavailable
  or crashes on a module.

## Adversarial tests

`tests/test_audit_adversarial.py` starts from an honest, locked project and applies one
cheat per test; every one must be rejected by the expected check. Run them with
`scripts/test.sh` (about two minutes; needs only the Lean toolchain, not Mathlib).
