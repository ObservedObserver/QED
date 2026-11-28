# QED

**A local harness that lets coding agents do machine-checked mathematics: counterexample search, a multi-agent prove/verify loop, a Lean 4 auditor that cannot be talked into accepting a fake proof, and a paper generator that only claims what was verified.**

> Status: v0.1, early. Tested on macOS (Apple silicon) with Lean `v4.36.0` / Mathlib `v4.36.0`. Linux is supported by design but untested.

QED works with Claude Code, Codex, Antigravity, Cursor, and any agent that can run shell commands. It has two layers:

- a small CLI, `qed`, with deterministic behaviour and `--json` output;
- three skills (`SKILL.md`) that teach an agent the research workflow.

The workflow follows the harness described in *Cogentic: Multi-Agent Orchestration for Automated Proof Discovery* ([arXiv:2609.40324](https://arxiv.org/abs/2609.40324)) — orchestrator, parallel provers, adversarial verifiers, a record of failures, a ledger of verified lemmas — and adds deterministic referees: Python for falsification, Lean 4 for proof. QED is an independent implementation based on the public paper.

## What you get

| Command | What it does |
| --- | --- |
| `qed setup` / `qed doctor` | Registers the skills with your agents (with backups and `--dry-run`), installs Lean 4 + the **precompiled** Mathlib cache, a SymPy environment and a LaTeX engine; then verifies everything with a real Mathlib build. |
| `qed init` | Creates a research workspace `.math-research/` whose Lean project shares one Mathlib install (a new workspace costs megabytes, not gigabytes). |
| `qed falsify` | Tests a claim on small cases with exact arithmetic *before* anyone tries to prove it. |
| `qed search` | Finds real Mathlib declarations; `--check` asks Lean whether a name exists and prints its exact type. |
| `qed lit` | arXiv metadata, abstracts and LaTeX-source excerpts. |
| `qed lock` / `qed audit` | Locks the target statement, then decides whether it was really proved. |
| `qed ledger` | The only way a lemma enters the verified ledger (it re-runs the audit), and the only way a refuted claim is recorded (it requires a counterexample on file). |
| `qed paper` | Builds an arXiv-style PDF in which every verification claim is generated from the audit report. |

## The audit

`lake build` exiting with 0 proves nothing: a file with `sorry` compiles, and so does a proof of a different theorem. `qed audit` accepts a project only if all of these hold:

| Check | Catches |
| --- | --- |
| `source_scan` | `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, kernel-bypass options |
| `build` | anything that does not compile from a clean state |
| `kernel_sorry` | a `sorry` hidden anywhere — read from the kernel's axiom list, not from the text |
| `axioms` | any axiom beyond `propext`, `Classical.choice`, `Quot.sound` |
| `statement_integrity` | a theorem that was weakened, restricted, or whose *definitions* were quietly changed after the statement was locked |
| `kernel_replay` | environment tampering (`leanchecker` re-checks the compiled modules) |

When the build fails, compiler output is normalized into categories (`missing_import`, `unknown_identifier`, `type_mismatch`, `instance_failed`, `tactic_failed`, `syntax_error`, `timeout`) with a hint for the next step.

The test suite attacks the auditor with one cheat per test — including a `sorry` behind a custom tactic that contains no forbidden word, an inconsistent axiom smuggled in through another module, a contradictory hypothesis added to the target, a definition hollowed out while the theorem text stays byte-identical, and an instance that silently redefines `*`. Details and limits: [docs/audit.md](docs/audit.md).

## Install

Requirements: macOS or Linux, `git`, `curl`, Python ≥ 3.9. Disk: about 3 GB for the Lean toolchain plus about 7 GB for the full Mathlib cache (see below for less).

```bash
git clone <repository-url> QED
cd QED
./bin/qed setup --dry-run     # shows every action, changes nothing
./bin/qed setup               # installs; ends by running `qed doctor`
```

`setup` copies the skills into the agents it detects (`~/.claude/skills`, `~/.codex/skills`, `~/.gemini/antigravity/skills`, `~/.cursor/skills`, `~/.agents/skills`), moving anything it would overwrite to `~/.qed/backups/`, and links `qed` into `~/.local/bin`. Restart your agent afterwards.

**Short on disk?** Fetch only the part of Mathlib you need; more can be added later with the same flag.

```bash
./bin/qed setup --mathlib-modules "Mathlib.Tactic"    # about 2.6 GB instead of 7 GB
```

Check the installation at any time:

```bash
qed doctor
```

## Use it

With an agent, after `setup`, just ask:

> Use the qed-research skill. Problem: prove that for every natural number n ≥ 4, 2·n! < nⁿ. I want a Lean-verified result and a PDF.

By hand, the same loop looks like this:

```bash
qed init --problem "For every natural number n >= 4, 2 * n! < n^n."
cd .math-research

# 1. Try to break the claim first
qed falsify --forall "n=range(1,60)" --claim "2*factorial(n) < n**n" --label "all n"
#    -> COUNTEREXAMPLE n=1, n=2: the hypothesis n >= 4 (in fact n >= 3) matters

# 2. State the target in lean/Research/Main.lean with proof `sorry`, then lock it
qed lock -t Research.two_mul_factorial_lt

# 3. Prove it; look names up instead of guessing
qed search factorial lt pow
qed search --check Nat.factorial_lt Nat.pow_succ

# 4. Let the auditor decide
qed audit                      # ACCEPTED or REJECTED, with reasons

# 5. Write it up
qed paper init                 # then fill paper/sections/*.tex
qed paper build                # -> paper/paper.pdf
```

## A real run

[`examples/`](examples/README.md) contains complete, unedited runs with all artifacts. The main one takes a lemma from a recent paper on approximate Nash equilibria (the "kite lemma") and gives the same problem to three setups using the same model:

| | single prompt, no tools | plain agent + Lean | QED |
| --- | --- | --- | --- |
| Sorry-free Lean proof passing `qed audit` | yes | yes | yes |
| Time | 12.8 min | 3.2 min | 32 min (54 with the paper) |
| Tokens | 158 k | 96 k | ≈ 1.47 M |
| Statement locked and independently reviewed before proving | no | no | yes |
| Noticed the claim as stated is weaker than intended | no | no | yes, and proved the stronger explicit version |
| False neighbouring claims found (exact counterexamples) | 0 | 0 | 7 |
| Output | prose + Lean | prose + Lean | [28-page PDF](examples/kite-lemma/qed-run/paper/paper.pdf) with generated audit appendix, verified ledger, record of attempts |

Read that table honestly: **on this problem the harness was not needed to obtain a correct proof.** A current frontier model produced one from a single prompt, and neither control cheated. What QED added was a verdict you do not have to take on trust, a stronger theorem, a map of what is false nearby, and a write-up that separates what the machine checked from what it did not — at roughly 15× the tokens.

On a target that is out of reach (the main theorem of a 47-page paper), both the plain agent and QED stopped without claiming success. QED left a locked statement, a rejected audit, 20 verified lemmas and a record of what blocked it.

## How it fits together

```text
problem ──► falsify ──► formalize + LOCK ──► rounds ──► audit: ACCEPTED ──► paper
                                             │
                 briefings → provers (parallel) → verifiers (per draft + cross)
                                             │
              record.md (failures)   verified_ledger.md (audited lemmas)   standing_instructions.md
```

More in [docs/architecture.md](docs/architecture.md). The skills are plain Markdown: [`skills/qed-research`](skills/qed-research/SKILL.md), [`skills/qed-setup`](skills/qed-setup/SKILL.md), [`skills/qed-paper`](skills/qed-paper/SKILL.md).

## Limits

- The audit checks that the locked Lean statement is proved. Whether that statement faithfully expresses the informal problem is a judgment; QED makes it visible (lock, adversarial review, disclosure in the paper) but cannot make it for you.
- The lock file is tamper-evident, not tamper-proof. Keep the fingerprint somewhere the prover does not write.
- `qed falsify` gives evidence, never proof; reports say how many cases were checked.
- Generated papers are unreviewed drafts. The disclosure block cannot be removed.
- One benchmark, one model, one machine. Do not read the numbers above as general.

## Development

```bash
scripts/test.sh        # about 2 minutes; needs the Lean toolchain, not Mathlib
```

## License

Apache-2.0. See [LICENSE](LICENSE).
