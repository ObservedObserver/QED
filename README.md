# QED

**Turn your coding agent into a machine-checked mathematician.**

Coding agents are great at writing plausible-sounding math proofs. QED puts the **Lean 4 kernel** in charge: one setup command wires Claude Code, Codex, Antigravity, or Cursor into a shared precompiled Mathlib cache, memory-safe local builds, Python/SymPy counterexample search, a 6-gate anti-cheating auditor, and an arXiv LaTeX pipeline that only claims what the kernel actually verified.

> Status: v0.1, early. Tested in CI on Linux (`ubuntu-latest`) and macOS (Apple silicon) with Lean `v4.36.0` / Mathlib `v4.36.0`.

## Why QED exists

Ask a coding agent on a clean machine to prove a nontrivial theorem and one of four things usually happens:

1. It hands you natural-language prose with hidden jumps you have to check by hand.
2. It tries to bootstrap Lean and triggers a multi-hour, multi-GB from-source Mathlib compile.
3. Parallel `lean` workers blow past memory limits and OOM-crash your laptop.
4. `lake build` exits `0`, hiding a `sorry`, `native_decide`, custom `axiom`, or quietly weakened theorem statement.

QED solves the infrastructure and verification contract in two thin layers — **no bloated MCP schemas**:

- a stdlib-only CLI, `qed`, with deterministic checks, host-scaled memory limits, and `--json` output;
- three plain-Markdown skills (`SKILL.md`) teaching a disk-backed prove/verify/ledger workflow inspired by *Cogentic* ([arXiv:2609.40324](https://arxiv.org/abs/2609.40324)), extended with deterministic referees (Python for falsification, Lean 4 for proof). QED is an independent implementation based on the public paper.

## Install

Requirements: macOS or Linux, `git`, `curl`, Python ≥ 3.9. Disk: ~3 GB for the Lean toolchain plus ~2.6 GB for a partial Mathlib cache (or ~7 GB for full Mathlib).

```bash
git clone https://github.com/ObservedObserver/QED.git
cd QED
./bin/qed setup --dry-run                             # preview every change first
./bin/qed setup --mathlib-modules "Mathlib.Tactic"    # fast install (~2.6 GB cache)
# or `./bin/qed setup` for the full Mathlib cache (~7 GB)
```

`qed setup` detects installed coding agents (`~/.claude/skills`, `~/.codex/skills`, `~/.gemini/antigravity/skills`, `~/.cursor/skills`, `~/.agents/skills`), backs up anything it would overwrite to `~/.qed/backups/`, installs Lean 4 + precompiled Mathlib `.olean` caches + SymPy + Tectonic LaTeX, links `qed` into `~/.local/bin`, and finishes by running `qed doctor` on a real Mathlib build. Restart your agent afterwards.

## Use it

After `setup`, open your coding agent and ask:

> Use the qed-research skill. Problem: prove that for every natural number n ≥ 4, 2·n! < nⁿ. I want a Lean-verified result and a PDF.

Every command also works directly from the terminal:

```bash
qed init --problem "For every natural number n >= 4, 2 * n! < n^n."
cd .math-research

# 1. Try to break the claim before proving it
qed falsify --forall "n=range(1,60)" --claim "2*factorial(n) < n**n" --label "all n"
#    -> COUNTEREXAMPLE n=1, n=2: the hypothesis n >= 4 (in fact n >= 3) matters

# 2. State the target in lean/Research/Main.lean with proof `sorry`, then lock it
qed lock -t Research.two_mul_factorial_lt

# 3. Look up real Mathlib names instead of guessing
qed search factorial lt pow
qed search --check Nat.factorial_lt Nat.pow_succ

# 4. Let the auditor decide
qed audit                      # ACCEPTED (0), REJECTED (1), or INCOMPLETE (2)

# 5. Build an honest manuscript
qed paper init                 # fill paper/sections/*.tex
qed paper build                # -> paper/paper.pdf (verification claims generated from audit.json)
```

## An auditor your agent can't sweet-talk

`lake build` exiting `0` proves nothing: a file with `sorry` compiles, and so does a proof of a weaker theorem. `qed audit` accepts a project only if **all six gates pass**:

| Gate | What it catches |
| --- | --- |
| `source_scan` | `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `@[implemented_by]`, `@[extern]`, kernel-bypass options |
| `build` | anything that does not compile from a clean state (refuses to compile uncached Mathlib modules from source) |
| `kernel_sorry` | a `sorry` hidden anywhere — read from the kernel's axiom closure, not from text |
| `axioms` | any axiom beyond `propext`, `Classical.choice`, `Quot.sound` (or any custom project axiom) |
| `statement_integrity` | a theorem that was weakened, restricted, renamed, or whose underlying *definitions* or *instances* were silently altered after `qed lock` |
| `kernel_replay` | environment tampering (`leanchecker` independently replays every compiled module in a fresh kernel) |

If `leanchecker` is unavailable, crashes, times out, or exceeds its memory budget, the audit returns `INCOMPLETE` (exit 2). Any failed check takes precedence and returns `REJECTED` (exit 1). Only `ACCEPTED` (exit 0) admits a lemma to the ledger or allows the paper to build.

Compiler errors are normalized into structured categories (`missing_import`, `unknown_identifier`, `type_mismatch`, `instance_failed`, `tactic_failed`, `syntax_error`, `timeout`) with actionable hints.

The adversarial suite ([`tests/test_audit_adversarial.py`](tests/test_audit_adversarial.py)) attacks the auditor with **22 concrete cheats** — including a `sorry` hidden behind a custom tactic with zero forbidden words in source, an inconsistent axiom smuggled through another module, a definition hollowed out while the theorem text stays byte-identical, and a local instance silently redefining `*`. Details and limits: [docs/audit.md](docs/audit.md).

## Memory-safe by default

Unbounded `lean` kernel reductions and parallel `lake build` workers can OOM-crash even 64 GB machines. Every QED command enforces resource safety automatically:

- **Shared Mathlib, tiny workspaces**: `qed init` symlinks `~/.qed/lean-base`'s Mathlib cache so each workspace costs megabytes, not gigabytes, and QED refuses to trigger from-source Mathlib builds.
- **Host-scaled heap & RSS caps**: `qed init` writes `moreLeanArgs = ["-M<MB>"]` scaled to host RAM; `qed audit`, `qed lock`, `qed ledger`, `qed search`, and `qed falsify` cap build concurrency (`QED_MAX_JOBS`), serialize project builds with a file lock, and enforce a live process-group RSS watchdog (`QED_MAX_RSS_MB`).
- **Scoped incremental ledger**: `qed ledger add` cleans, compiles, and replays only the target lemma's import closure, keeping intermediate lemma admission fast without wiping unrelated compiled modules or being blocked by unfinished sibling drafts.

## Real runs

[`examples/`](examples/README.md) contains complete, unedited local runs you can re-verify yourself in two commands.

### 1. Recent theorem showcase: Shifted Lonely Runner for $k = 4$ (`examples/shifted-lonely-runner-k4/`)

Target: the **Shifted Lonely Runner Conjecture for 4 moving runners** (5 runners total, proved in June 2025 by Alcántara, Criado, and Santos, [arXiv:2506.13379](https://arxiv.org/abs/2506.13379) — not in Mathlib).

- **Local run**: Apple M4 Max (64 GB), Codex CLI + `qed-research`, partial `Mathlib.Tactic` cache only.
- **Result**: **40 min (1 round) → `ACCEPTED` (6/6 gates)** — 28 Lean modules, 11,813 lines, clean build in **138.3 s**, 0 warnings, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), locked SHA-256 fingerprint match, and **27/27 modules replayed by `leanchecker` in a fresh kernel**.
- **Research trail**: literature briefing, 17 logged `qed falsify` checks (including refuting the stronger radius $21/100$ at speeds $(1,2,3,4)$), and 4 intermediate theorems admitted to `verified_ledger.md`.

Re-verify it on your own machine after `qed setup --mathlib-modules "Mathlib.Tactic"`:

```bash
qed link examples/shifted-lonely-runner-k4/lean
qed audit --project examples/shifted-lonely-runner-k4/lean
```

### 2. Controlled comparison: the kite lemma (`examples/kite-lemma/`)

The same problem statement (approximate Nash equilibria in bimatrix games) given to three setups using the same model and an already-configured Lean + Mathlib environment:

| | single prompt, no tools | plain agent + Lean | QED |
| --- | --- | --- | --- |
| Sorry-free Lean proof passing `qed audit` | yes | yes | yes |
| Time | 12.8 min | 3.2 min | 32 min (54 with the paper) |
| Tokens | 158 k | 96 k | ≈ 1.47 M |
| Statement locked and independently reviewed before proving | no | no | yes |
| Noticed the claim as stated is weaker than intended | no | no | yes, and proved the stronger explicit version |
| False neighbouring claims found (exact counterexamples) | 0 | 0 | 7 |
| Output | prose + Lean | prose + Lean | [28-page PDF](examples/kite-lemma/qed-run/paper/paper.pdf) with generated audit appendix, verified ledger, record of attempts |

Read that table honestly: **once Lean + Mathlib are already set up, a frontier model does not need a Markdown workflow to prove an approachable lemma.** What QED gives you is the full local verification environment out of the box, a verdict you do not have to take on trust, systematic boundary falsification, and a write-up that mechanically separates kernel-checked theorems from prose.

On an out-of-reach ceiling test (the main theorem of a 47-page graph reconstruction paper, [`examples/edge-reconstruction-ceiling/`](examples/edge-reconstruction-ceiling/)), both the plain agent and QED stopped honestly; QED left a locked target, a rejected audit, 20 verified lemmas, and a structured record of what blocked it.

## Commands at a glance

| Command | What it does |
| --- | --- |
| `qed setup` / `qed doctor` | Registers skills with detected agents (with backups and `--dry-run`), installs Lean 4 + **precompiled** Mathlib cache, SymPy, and LaTeX, then runs a real Mathlib smoke build. |
| `qed init` / `qed link` | Creates `.math-research/` sharing one Mathlib install, or links an existing Lean project (such as an example) to the shared cache. |
| `qed falsify` | Tests claims on small cases with exact arithmetic *before* investing in a proof. |
| `qed search` | Finds Mathlib declarations; `--check` asks Lean whether a name exists and prints its exact type. |
| `qed lit` | Fetches arXiv metadata, abstracts, and LaTeX-source excerpts. |
| `qed lock` / `qed audit` | Locks the target theorem fingerprint, then runs the 6-gate zero-cheating audit. |
| `qed ledger` | Admits scoped, independently audited lemmas (`add`), records counterexample-backed dead ends (`exclude`), or re-verifies every entry (`verify`). |
| `qed paper` | Builds an arXiv-style PDF in which every verification claim is generated directly from `audit.json`. |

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

- The audit proves that the locked Lean statement holds. Whether that formal statement faithfully captures the informal mathematical problem is a human (or adversarial-reviewer) judgment — QED makes it visible (lock, review, disclosure in the paper) but cannot make it for you.
- `qed-lock.json` is tamper-evident, not tamper-proof. Keep the fingerprint somewhere the prover does not write.
- `qed falsify` gives evidence, never proof; reports state exact coverage.
- Generated papers are unreviewed drafts. The disclosure block cannot be removed.
- Example timings reflect one model on one machine; treat them as concrete demonstrations, not universal benchmarks.

## Development

```bash
scripts/test.sh                  # ~3 minutes; 101 unit & adversarial tests (needs Lean toolchain, not Mathlib)
scripts/test.sh --strict         # fail instead of skipping if Lean, npm, or Unicode LaTeX is missing
scripts/verify-npm-package.sh    # pack tarball, verify manifest, run installed CLI outside the checkout
scripts/verify-mathlib-e2e.sh    # full Mathlib setup, doctor, lock/ledger/audit/paper & historical example check
```

## License

Apache-2.0. See [LICENSE](LICENSE).
