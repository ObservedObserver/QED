# Architecture

QED has two layers that are useless apart:

- **Tools** — a small CLI (`qed …`) with deterministic behaviour and `--json` output.
- **Method** — three `SKILL.md` files that tell a coding agent how to use the tools to run
  a research loop.

```text
            problem statement
                   │
        ┌──────────▼──────────┐        qed lit / qed search      background
        │      Phase 0        │──────► qed falsify               kill false variants early
        │  formalize + LOCK   │──────► qed lock                  statement fingerprint
        └──────────┬──────────┘
                   │
   ┌───────────────▼────────────────────────────────────────────────────┐
   │ ROUND                                                              │
   │   plan directions → independent briefings → provers (parallel)     │
   │        │                                                           │
   │        ▼                                                           │
   │   verifier per draft + cross verifier        (adversarial prose)   │
   │   qed falsify, qed audit                     (the machine decides) │
   │        │                                                           │
   │        ├─► record.md             what was tried, what killed it    │
   │        ├─► verified_ledger.md    only via `qed ledger add` (audit) │
   │        └─► standing_instructions.md   process rules, no math       │
   └───────────────┬────────────────────────────────────────────────────┘
                   │  qed audit: ACCEPTED on the locked target
        ┌──────────▼──────────┐
        │     qed paper       │  LaTeX + PDF; every verification claim generated
        └─────────────────────┘  from the audit report
```

## Relation to Cogentic

The loop follows the harness described in *Cogentic: Multi-Agent Orchestration for
Automated Proof Discovery* (arXiv:2609.40324): an orchestrator that does no mathematics,
per-prover briefings written by independent summarizers, provers working in parallel on
assigned directions, two adversarial verification layers, a record of failed attempts, a
ledger of verified fragments, and a process advisor that adjusts standing instructions.
Shared state lives on disk and agents are handed paths, not transcripts.

Cogentic verifies in natural language. QED adds deterministic referees to the same loop:

| Role in the loop | Cogentic | QED |
| --- | --- | --- |
| Is this claim even true? | provers / verifiers | `qed falsify` first (exact arithmetic, small cases) |
| Does this lemma exist? | model memory | `qed search --check` asks Lean |
| Is the draft correct? | adversarial verifiers | adversarial verifiers **and** `qed audit` |
| What may later rounds reuse? | ledger of re-verified fragments | ledger of Lean lemmas admitted only through the audit |
| Final manuscript | formal writer + paper verifier | `qed paper`: prose by the agent, verification claims generated |

QED is an independent implementation based on the public paper; it shares no code with
Cogentic and has not been compared against it.

## Layout

```text
bin/qed                    launcher (bash); bin/qed.js for npx
src/qed/                   stdlib-only Python package
  setup_cmd.py doctor.py   toolchain bootstrap and health check
  audit.py lexer.py diagnose.py   the auditor
  lean/QedAudit.lean.tmpl  metaprogram that dumps kernel-level facts as JSON
  falsify.py pylib/        counterexample search
  search.py lit.py         Mathlib and arXiv lookup
  workspace.py             qed init, qed ledger
  paper.py                 manuscript assembly
skills/                    qed-research, qed-setup, qed-paper
templates/                 lean-project, workspace, latex-arxiv
tests/                     unit and adversarial tests
examples/                  real runs with their artifacts
```

## Shared Mathlib

`qed setup` creates one Lean project (`~/.qed/lean-base`) pinned to a Mathlib release and
downloads its precompiled cache. `qed init` gives each research workspace its own Lake
project whose `.lake/packages` is a symlink to the base project's, plus a copy of its
manifest and toolchain file. A new workspace therefore costs megabytes and builds in
seconds, and all workspaces agree on the Lean and Mathlib versions.

A workspace's Lean project is an ordinary Lake project. Outside QED it can be reproduced
with `lake exe cache get && lake build` after removing the symlink.
