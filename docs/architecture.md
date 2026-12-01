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
bin/qed, bin/qed.js            shell and npm launchers
.claude-plugin/                Claude Code plugin and marketplace manifests
src/qed/                       stdlib-only Python CLI
  __main__.py, cli.py          entry point and command parsers
  setup_cmd.py, runtime.py     setup, uninstall, persistent app and install manifest
  harnesses.py, shell_rc.py    host detection, skill paths and shell PATH blocks
  cache_cmd.py, doctor.py      shared Mathlib cache and toolchain checks
  paths.py, proc.py, net.py    locations, process limits, locks and downloads
  audit.py, lexer.py           statement locks, source checks and kernel audit
  diagnose.py                  compiler error classification
  lean/QedAudit.lean.tmpl      dump kernel declarations, dependencies and axioms
  falsify.py, pylib/           Python counterexample search and script helpers
  search.py, lit.py            Mathlib and arXiv lookup
  workspace.py                 workspace creation, cache linking and ledger
  paper.py                     manuscript assembly
skills/                        qed-research, qed-setup, qed-paper
templates/                     lean-project, workspace, latex-arxiv
tests/                         unit, acceptance and adversarial tests
examples/                      archived runs and audit reports
```

## Shared Mathlib

`qed setup` creates one Lean project (`~/.qed/lean-base`) pinned to a Mathlib release and
downloads its precompiled cache. `qed init` gives each research workspace its own Lake
project whose `.lake/packages` is a symlink to the base project's, plus a copy of its
manifest and toolchain file. A new workspace therefore costs megabytes and builds in
seconds, and all workspaces agree on the Lean and Mathlib versions.

A workspace's Lean project is an ordinary Lake project. Outside QED it can be reproduced
with `lake exe cache get && lake build` after removing the symlink.

## Memory and build safety

Lean kernel reductions and parallel Lake workers can rapidly consume tens of gigabytes of RAM
even on 64 GB machines. QED bounds memory usage on every host by default:

- `qed init` writes a host-scaled `moreLeanArgs = ["-M<MB>"]` cap into the project's `Research`
  library in `lakefile.toml` (without invalidating precompiled Mathlib `.olean` caches).
- `qed audit`, `qed lock`, `qed ledger`, `qed search`, and `qed falsify` enforce bounded build
  concurrency (`QED_MAX_JOBS`), per-process `-M` heap limits (`QED_LEAN_MEMORY_MB`), and a live
  process-group RSS watchdog (`QED_MAX_RSS_MB`).
- `qed ledger add` scopes its clean rebuild, environment dump, and `leanchecker` replay to the
  target lemma's import closure so incremental verification stays fast and preserves unrelated
  compiled modules.

[Documentation index](README.md) · [Host guide](hosts.md)
