# AGENTS.md

## Project Overview

**QED** is an open-source local agentic harness for machine-checked mathematical research. It equips general-purpose coding agents (Claude Code, Codex, Antigravity, Cursor, and any bash-capable agent) with the local infrastructure, verification guardrails, and structured workflows needed to go from a problem statement to a Lean 4–verified proof and an arXiv-style LaTeX paper—without requiring users to manually configure Lean/Mathlib or write domain-specific prompts.

The workflow is inspired by the disk-backed multi-agent prove–verify architecture of *Cogentic* (`arXiv:2609.40324v2`), extended with deterministic local tooling (Python/SymPy falsification, Lean 4 compilation, strict axiom auditing, and automated LaTeX generation).

## Core Design Principles

1. **Dual-layer delivery (`SKILL.md` + thin CLI)**: Pair concise `SKILL.md` methodology instructions with lightweight, host-agnostic CLI commands. Prefer focused CLI subcommands over bloated tool schemas that consume agent context.
2. **Zero-friction setup**: Non-experts should be able to install and run the full stack via a single `setup` flow (auto-detecting installed coding agents, backing up existing configs, pulling precompiled Mathlib caches, and verifying with `doctor`).
3. **Evidence vs. conjecture separation**: Keep unverified attempts (`attempts/`) strictly separated from machine-verified results (`verified_ledger.md` and compilable `.lean` modules). Only lemmas that pass clean Lean compilation and zero-cheating audits enter the verified ledger.
4. **Zero-cheating verification**: Never treat `lake build` exit code 0 alone as sufficient proof. Always enforce zero `sorryAx`, standard-axiom-only `#print axioms` checks, and statement-integrity locks, and normalize compiler failures into structured error categories.
5. **Honest scientific disclosure**: Generated papers must clearly separate machine-verified theorems from natural-language exposition and include the raw axiom audit output.

## Repository Structure

```text
QED/
├── README.md                  # Public overview, installation, architecture, and examples
├── AGENTS.md                  # Repo architecture & guidelines for coding agents
├── skills/
│   ├── qed-research/SKILL.md  # Orchestrated prove–verify–ledger research loop
│   ├── qed-setup/SKILL.md     # Local Lean 4 / Mathlib bootstrap and diagnostics
│   └── qed-paper/SKILL.md     # Verified report + Lean tree -> LaTeX PDF pipeline
├── bin/                       # `qed` launcher (bash) and `qed.js` (npx)
├── src/qed/                   # Stdlib-only Python CLI: setup, doctor, audit, falsify, search, lit, ledger, paper
├── scripts/                   # Developer scripts (test runner)
├── tests/                     # Unit tests and adversarial audit tests (Lean fixture without Mathlib)
├── templates/
│   ├── lean-project/          # Preconfigured Lean 4 + Mathlib lakefile template
│   ├── workspace/             # .math-research/ ledger, record, and standing instruction templates
│   └── latex-arxiv/           # Clean arXiv/AMS LaTeX template with audit appendix macros
├── examples/                  # Real end-to-end runs with all artifacts (Lean sources, audit reports, PDFs)
└── docs/                      # Public technical documentation
```

## Modules

1. **`setup` & `doctor`**
   - Detect installed coding agents (Claude Code, Codex, Antigravity, Cursor), support `--dry-run`, back up existing configs, and register `QED` skills and CLI paths.
   - Bootstrap `elan`, Lean 4, Mathlib precompiled `.olean` caches (`lake exe cache get`), Python/SymPy, and LaTeX (`tectonic` / `latexmk`).
   - Provide `qed doctor` to verify end-to-end health with a minimal Mathlib theorem build.

2. **Research Workflow (`skills/qed-research/SKILL.md`)**
   - Disk-backed workspace (`.math-research/`) storing `problem.md`, `briefings/`, `attempts/`, `verdicts/`, `record.md`, `verified_ledger.md`, and `standing_instructions.md`.
   - Pass long documents by file path rather than inlining full histories into agent prompts.
   - Coordinate parallel proof/counterexample exploration, adversarial verification, isolated lemma extraction into the verified ledger, and cross-round process adjustments.

3. **Research Toolbox (`falsify`, `search`, `lit`)**
   - `falsify`: Run fast Python/SymPy/NumPy counterexample checks and small-case exploration before investing in formal proof attempts.
   - `search`: Query Mathlib declarations, signatures, and import paths (local index and/or online search) to reduce hallucinated APIs.
   - `lit`: Fetch lightweight arXiv metadata, abstracts, and source excerpts for background lookup.

4. **Zero-Cheating Lean Auditor (`audit`)**
   - Run clean `lake build`.
   - Reject any `sorry`, `admit`, or `sorryAx` dependency.
   - Verify `#print axioms <Theorem>` contains only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
   - Enforce statement-integrity checks against the locked target theorem signature.
   - Normalize Lean compiler errors into structured failure categories (`missing_import`, `unknown_identifier`, `type_mismatch`, `tactic_failed`, `timeout`).

5. **Paper Compiler (`paper`)**
   - Transform `.math-research/` artifacts, verified `.lean` modules, and audit reports into a self-contained arXiv-style `.tex` manuscript and compiled `.pdf`, with automated build-error checks.

## Engineering Guidelines

- Keep all public docs, skills, scripts, and examples portable (no hardcoded machine-specific absolute paths or secrets).
- Back `audit` with adversarial unit tests covering intentional `sorry`, custom `axiom` injection, and altered theorem statements. Every new way of cheating that is discovered gets a test in `tests/test_audit_adversarial.py`.
- Run `scripts/test.sh` before committing; it needs the Lean toolchain but not Mathlib.
- Never let a QED command trigger a from-source build of Mathlib (check for cached `.olean` files first and refuse with a hint).
- QED commands that read-modify-write shared state (audits of one project, the ledger) must hold the file lock in `src/qed/proc.py`: provers run in parallel.
- Prefer clean, modular, zero-magic CLI interfaces with machine-readable `--json` output where helpful for agent consumption.
