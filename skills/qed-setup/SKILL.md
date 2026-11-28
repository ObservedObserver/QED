---
name: qed-setup
description: Install, repair and diagnose the local QED toolchain - Lean 4 (elan), the Mathlib precompiled cache, the Python/SymPy falsification environment, a LaTeX engine, and QED skill registration for Claude Code, Codex, Antigravity and Cursor. Use when `qed` or `lake` is missing, `qed doctor` fails, a Lean import reports a missing `.olean`, Mathlib tries to compile from source, or the user asks to set up or fix a Lean 4 / Mathlib environment.
---

# QED setup and diagnostics

## Check first

```bash
qed doctor          # full check, includes a real Mathlib theorem build (~15 s when healthy)
qed doctor --json   # same, machine-readable: checks[] with id, ok, detail, fix
```

Every failed check prints a `fix:` line. Apply it, then re-run `qed doctor` until it reports
`All required checks passed`. Checks marked `!` are optional (agent registration, PATH).

## Install or repair

```bash
qed setup --dry-run   # preview every action; changes nothing
qed setup             # apply
```

`qed setup` is idempotent. It:

1. copies the QED skills into each detected agent (`~/.claude/skills`, `~/.codex/skills`,
   `~/.gemini/antigravity/skills`, `~/.cursor/skills`, `~/.agents/skills`); anything it would
   overwrite is first moved to `~/.qed/backups/<timestamp>/`;
2. links the `qed` command into `~/.local/bin`;
3. creates a Python venv with SymPy and NumPy in `~/.qed/venv` (used by `qed falsify`);
4. finds a LaTeX engine, or downloads the single-binary `tectonic` into `~/.qed/bin`;
5. installs `elan` if absent, creates the shared Lean project `~/.qed/lean-base` pinned to a
   Mathlib release, and downloads the **precompiled** Mathlib cache (`lake exe cache get`);
6. runs `qed doctor`.

Useful flags: `--agents claude,codex` (or `all` / `none`), `--skip lean,latex,...`,
`--mathlib-modules "Mathlib.Tactic Mathlib.Analysis.Convex.Basic"`.

Ask the user before running `qed setup` for the first time on their machine: it downloads
several GB and writes into their agent configuration. Show them the `--dry-run` output.

## Disk space

A full Mathlib cache needs roughly 6–7 GB plus ~3 GB for the Lean toolchain. On a tight
disk, fetch only what is needed — the cache tool downloads a module together with everything
it imports:

```bash
qed setup --mathlib-modules "Mathlib.Tactic"
cd ~/.qed/lean-base && lake exe cache get Mathlib.Combinatorics.SimpleGraph.Basic   # add more later
```

Research workspaces created by `qed init` symlink their `.lake/packages` to the base
project, so each new workspace costs a few MB, not a second copy of Mathlib.

## Common failures

| Symptom | Cause | Fix |
| --- | --- | --- |
| `object file '…/Mathlib/X.olean' of module Mathlib.X does not exist` | module not in the (partial) cache | `cd ~/.qed/lean-base && lake exe cache get Mathlib.X` |
| Lake starts building hundreds of `Mathlib.*` files | cache missing or toolchain mismatch | stop it; `cd ~/.qed/lean-base && lake exe cache get`; never run `lake update` in a workspace |
| `unknown module prefix 'Mathlib'` | not inside a Lake project that requires Mathlib | work inside `.math-research/lean/` (`qed init`) |
| `lake: command not found` | elan not on PATH | `source ~/.elan/env` or add `~/.elan/bin` to PATH (the `qed` CLI finds it by itself) |
| `qed: command not found` | `~/.local/bin` not on PATH | add it to the shell profile, or call `<repo>/bin/qed` directly |
| `certificate verify failed` from Python | Python without CA bundle | QED uses `curl` for downloads; make sure `curl` is installed |
| Workspace says packages are missing | base project was moved or deleted | `qed setup`, then recreate the symlink: `ln -s ~/.qed/lean-base/.lake/packages .math-research/lean/.lake/packages` |
| LaTeX: font not found / engine missing | no Unicode engine | `qed setup` (installs tectonic) |

Do not "fix" a failing environment by editing `lean-toolchain` or the Mathlib revision in a
workspace: the toolchain, Mathlib revision and cache must match exactly, and the base
project is the single place where they are pinned.
