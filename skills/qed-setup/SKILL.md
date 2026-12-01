---
name: qed-setup
description: Install, repair and diagnose the local QED toolchain - Lean 4 (elan), the Mathlib precompiled cache, the Python/SymPy falsification environment, a LaTeX engine, and QED skill registration for supported coding agents. Use when `qed` or `lake` is missing, `qed doctor` fails, a Lean import reports a missing `.olean`, Mathlib tries to compile from source, or the user asks to set up or fix a Lean 4 / Mathlib environment.
---

# QED setup and diagnostics

Requires QED CLI >= 0.2.0.

## If `qed` is not installed yet

Check `command -v qed`, then `~/.qed/bin/qed --version`. Use the working
launcher for the commands below. If both are missing and the skills came from
a plugin or the skills CLI, ask the user before starting the bootstrap.
Preview the download and apply it with their approval:

```bash
npx -y qed-agents@latest setup --dry-run --skip agents
npx -y qed-agents@latest setup --yes --skip agents
```

Without Node.js, bootstrap directly from the release archive (do not clone the
repository into a temporary directory):

```bash
tmp=$(mktemp -d) &&
  curl -fsSL https://github.com/ObservedObserver/QED/archive/refs/tags/v0.2.1.tar.gz -o "$tmp/qed.tar.gz" &&
  tar xzf "$tmp/qed.tar.gz" -C "$tmp" &&
  "$tmp/QED-0.2.1/bin/qed" setup --yes --skip agents &&
  rm -rf "$tmp"
```

The launcher at `~/.qed/bin/qed` survives removal of the archive or npm cache.
Keep `--skip agents` on repairs when your plugin or skills CLI manages the skills.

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
qed setup --yes       # apply
```

Setup installs the QED skills for detected harnesses. Antigravity uses
`~/.gemini/config/skills`. Setup also syncs `~/.gemini/antigravity/skills` when
the legacy Antigravity directory exists. Gemini CLI uses `~/.gemini/skills`.
Setup backs up replaced skills under `~/.qed/backups/`.

After installation, use `~/.qed/bin/qed` when your shell cannot find `qed`.
This launcher also works after npm clears its cache. Setup creates the Python
environment for falsification, installs a LaTeX engine if needed, prepares the
shared Lean project and runs doctor.

Use `--agents claude,codex` to select harnesses and `--skip lean,latex` to
skip toolchains. The default quick profile downloads `Mathlib.Tactic` and its
imports. Use `--mathlib-modules "Module1 Module2"` for another initial selection.

Ask the user before running `qed setup --yes` for the first time on their machine: it downloads
several GB and writes into their agent configuration. Show them the `--dry-run` output.

## Disk space

Setup checks for 6 GiB free for the first quick install, or 11 GiB for
`--profile full`. To inspect or extend the cache after setup, run

```bash
qed cache status
qed cache get Mathlib.Combinatorics.SimpleGraph.Basic
qed cache get --all
```

Research workspaces created by `qed init` symlink their `.lake/packages` to the base
project, so each new workspace costs a few MB, not a second copy of Mathlib.

## Common failures

| Symptom | Cause | Fix |
| --- | --- | --- |
| `object file '…/Mathlib/X.olean' of module Mathlib.X does not exist` | module not in the (partial) cache | `qed cache get Mathlib.X` |
| Lake starts building hundreds of `Mathlib.*` files | cache missing or toolchain mismatch | stop it; `qed cache get --all`; never run `lake update` in a workspace |
| `unknown module prefix 'Mathlib'` | not inside a Lake project that requires Mathlib | work inside `.math-research/lean/` (`qed init`) |
| `lake: command not found` | elan not on PATH | `source ~/.elan/env` or add `~/.elan/bin` to PATH (the `qed` CLI finds it by itself) |
| `qed: command not found` | `~/.local/bin` not on PATH | add it to the shell profile, or call `~/.qed/bin/qed` directly |
| `certificate verify failed` from Python | Python without CA bundle | QED uses `curl` for downloads; make sure `curl` is installed |
| Workspace says packages are missing | base project was moved or deleted | `qed setup --yes`, then recreate the symlink: `ln -s ~/.qed/lean-base/.lake/packages .math-research/lean/.lake/packages` |
| LaTeX: font not found / engine missing | no Unicode engine | `qed setup --yes` (installs tectonic) |

Do not "fix" a failing environment by editing `lean-toolchain` or the Mathlib revision in a
workspace: the toolchain, Mathlib revision and cache must match exactly, and the base
project is the single place where they are pinned.

## Uninstall

Preview with `qed uninstall --dry-run`. Run `qed uninstall` to remove the
CLI, registered skills and managed shell PATH blocks. Use `qed uninstall --purge`
to also remove QED's shared Lean project and backups.
