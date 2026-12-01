# Using QED with your coding agent

A host reads three plain-Markdown skills. The research skill runs the proof
loop, the setup skill repairs the toolchain, and the paper skill turns an
accepted audit into a manuscript. Each skill directory can be installed on its own.

The host calls a shell command for each machine check. An npm bootstrap copies
the CLI and its assets to `~/.qed/app`. The usual shell launcher is
`~/.local/bin/qed`. The fallback at `~/.qed/bin/qed` also works after npm
clears its cache. Setup needs no MCP server or JSON/TOML settings edits.

## Host support matrix

Read the three evidence columns independently. Installer tests exercise file
placement and ownership in temporary homes. A live check asks a fresh session
to discover the skills, use the installed CLI and produce an `ACCEPTED` Lean
audit. A full research run records what a host did on a mathematical problem.

| Harness (setup selector) | Skill install path(s) | Installer & acceptance tests | Live fresh session (discovery + CLI + ACCEPTED audit) | Full research run (examples/) |
| --- | --- | --- | --- | --- |
| Claude Code (`--agents claude`) | `~/.claude/skills` | Covered | Claude Code 2.1.332, macOS arm64, 2026-11-30, QED 0.2.1 (split check: empty-home discovery; authenticated plugin audit under `--setting-sources project` with negative control, as empty-home Keychain login failed). | [kite-lemma](../examples/kite-lemma/), workflow evidence (pre-0.2.0 installer) |
| Codex CLI (`--agents codex`) | `~/.codex/skills` | Covered | codex-cli 0.172.0, macOS arm64, 2026-11-30, QED 0.2.1. Isolated home throughout. | [shifted-lonely-runner-k4](../examples/shifted-lonely-runner-k4/), workflow evidence (pre-0.2.0 installer) |
| Antigravity (`--agents antigravity`) | `~/.gemini/config/skills`, conditionally `~/.gemini/antigravity/skills` | Covered | Not live-tested here. `agy 1.5.18` required interactive OAuth in the isolated home. | None recorded |
| Cursor (`--agents cursor`) | `~/.cursor/skills` | Covered | Not live-tested here. Only the Cursor 3.29.15 GUI was installed. | None recorded |
| Gemini CLI (`--agents gemini`) | `~/.gemini/skills` | Covered | Not live-tested here. Gemini CLI 0.29.5 prompted for Code Assist login. | None recorded |
| OpenCode (`--agents opencode`) | `~/.config/opencode/skills` | Covered | Not live-tested here. OpenCode was absent. | None recorded |
| GitHub Copilot CLI (`--agents copilot`) | `~/.copilot/skills` | Covered | Not live-tested here. Copilot CLI was absent. | None recorded |
| Shared directory (`--agents agents`) | `~/.agents/skills` | Covered | N/A (shared directory, not a standalone host) | N/A |

The registry defines the paths. The acceptance tests cover detection,
installation, backups and selective removal. [Host registry](../src/qed/harnesses.py) · [Installer tests](../tests/test_setup_clients.py) · [Onboarding tests](../tests/test_iter2_onboarding.py)

### What the two live sessions checked

Codex started outside the checkout with an isolated home, its auth file and a
PATH with no pre-existing QED. It reported no QED skills before installation.
After setup it discovered all three, read the research skill and identified the
three audit exit codes and the fallback launcher.

Claude's startup metadata showed zero QED skills in an empty home. After
ordinary setup it listed all three. A separate plugin install in a clean home
exposed all three with the `qed:` namespace. Claude's keychain login required
a different arrangement for the authenticated turns. With project-only
settings, Claude reported no QED skills before loading the local plugin.
With the plugin loaded it read the research skill and identified the same
verdicts and fallback path.

Both hosts used an isolated CLI runtime and reused a prepared Lean base.
The quick doctor reports identified the installed app and its launcher.
Each host locked a square expansion over the naturals, replaced the placeholder
with a proof, and produced an audit report with all six gates passing.

## Setup and first call

On macOS or Linux, including WSL2 on Windows, use Git, curl, Python 3.9 or
later, and Node.js 18 or later for the npm entry points.

```bash
npx qed-agents setup
```

Setup detects local hosts. Select a specific one with the selector in the
matrix, or pass a comma-separated list. The default Quick profile fetches
`Mathlib.Tactic` and its imports. For a global npm installation use
`npm install -g qed-agents && qed setup`.

Open a fresh host session. Ask it to read the `qed-research` skill and run
`qed doctor --quick --json`. The `cli:runtime` and `cli:on_path` checks tell
you which runtime and executable the host can reach.

### Claude Code

Use ordinary setup for skills in `~/.claude/skills`, the persistent CLI and
Lean/Mathlib. To select Claude alone, pass `--agents claude`.

Claude can also manage the skills as a native plugin. Both command forms below
were tested with Claude Code 2.1.332 against a clean local snapshot of this
repository (not yet re-tested against the remote GitHub repository before the
`0.2.1` push). Using the GitHub marketplace source, run:

```bash
claude plugin install qed --marketplace ObservedObserver/QED
```

Or use the two-step form:

```bash
claude plugin marketplace add ObservedObserver/QED && claude plugin install qed@qed
```

The plugin cache measured about 3.8 MB with the snapshot's examples included.
The plugin supplies the skills. Install the CLI, Lean and Mathlib with

```bash
npx -y qed-agents@latest setup --skip agents
```

In a fresh plugin session, ask Claude to use `qed:qed-research`. Its setup
skill is `qed:qed-setup`.

### Codex CLI

Select `--agents codex` for `~/.codex/skills`. Start a fresh Codex session
in your research directory and ask it to use `qed-research`.

### Antigravity

The installer targets `~/.gemini/config/skills` for the app and the `agy`
CLI. If the legacy directory `~/.gemini/antigravity` exists, setup also syncs
the skills to `~/.gemini/antigravity/skills`.

A separate read-only observation on a configured machine found `agy 1.5.18`
reading all three QED skills from `~/.agents/skills`. The canonical directory
was absent and the legacy directory existed. That observation establishes
discovery from the shared directory only.

### Cursor and Cursor Cloud Agent

Local setup with `--agents cursor` installs to `~/.cursor/skills`.
A Cursor Cloud Agent runs on a remote machine. Your local `~/.qed/` runtime
and Mathlib cache are absent there. Check for a CLI and cache on the machine
where the proof will run.

### Gemini CLI

Select `--agents gemini` for `~/.gemini/skills`. Automatic detection checks
for the `gemini` executable or one of `~/.gemini/settings.json`,
`~/.gemini/extensions` and `~/.gemini/skills`. Antigravity's
`~/.gemini/config` alone does not trigger Gemini CLI registration.

### OpenCode, GitHub Copilot CLI and shared skills

Select `--agents opencode` for `~/.config/opencode/skills`, or
`--agents copilot` for `~/.copilot/skills`. If your host reads the shared
`~/.agents/skills` directory, select `--agents agents`.

For any other shell-capable host, install the toolchain without registering
skills. The terminal workflow uses the same CLI and audit contract.

```bash
npx qed-agents setup --agents none
```

### Without Node.js

Once the v0.2.1 tag is available, bootstrap from its source archive.
The extracted launcher copies the runtime to the persistent app directory.

```bash
tmp=$(mktemp -d) &&
  curl -fsSL https://github.com/ObservedObserver/QED/archive/refs/tags/v0.2.1.tar.gz -o "$tmp/qed.tar.gz" &&
  tar xzf "$tmp/qed.tar.gz" -C "$tmp" &&
  "$tmp/QED-0.2.1/bin/qed" setup --yes --skip agents &&
  rm -rf "$tmp"
```

This form assumes a plugin already owns the skills. Omit `--skip agents` to
install them for detected hosts. The fallback launcher survives deletion of
the temporary directory.

## Hosts without parallel subagents

**Documented workflow; not yet demonstrated in `examples/`.** The kite run
used subagents. The Shifted Lonely Runner record does not give a breakdown
of subagent use.

For an independent review, run the prover and adversarial verifier in separate
fresh sessions. Give each the paths it needs under `.math-research/`. The
verifier reads the problem, the draft and the locked statement from disk,
checks the hypotheses against the problem and writes its verdict.

In a single session, take the roles in sequence and reopen the files at each
switch. Note the reduced verifier independence in `record.md`.
[Role prompts](../skills/qed-research/references/roles.md)

Role scheduling changes the independence of the informal review. The Python
falsification checks, statement lock, kernel axiom checks and independent
`leanchecker` replay run the same way in either workflow.

## Troubleshooting and lifecycle

### The shell reports `qed: command not found`

Run the fallback directly in the host's shell, especially when a GUI starts
with a different PATH from your terminal.

```bash
~/.qed/bin/qed doctor --quick
~/.qed/bin/qed setup --add-path
```

The PATH update supports zsh (including `ZDOTDIR`), bash and fish. Open a
fresh shell and check `command -v qed`. If a foreign executable shadows
`~/.local/bin/qed`, use the fallback or put its directory first on PATH.
Keep `--skip agents` on setup calls when a plugin manages all the skills.

### Externally managed or duplicate skills

Setup with `--skip agents` records `skills_managed_externally` only when QED
manages no agent skills at all. If a plugin manages Claude while QED manages
Codex, `qed doctor` can warn on the optional `agent:claude` check. Leave that
warning alone or scope setup repairs to `--agents codex`.

If ordinary setup and the Claude plugin both installed the skills, remove
QED's user-level Claude copies with `qed uninstall --agents claude`.
The plugin, CLI, Lean base and other hosts remain available.

### Missing Mathlib module

Inspect the cache, then fetch the missing module and its imports. Fetch the
full cache if the project needs all of Mathlib.

```bash
qed cache status
qed cache get Mathlib.Combinatorics.SimpleGraph.Basic
qed cache get --all
```

### Upgrade or uninstall

For an npm-managed setup, upgrade with `npx -y qed-agents@latest setup --yes`.
Keep `--skip agents` if your plugin manages all the skills.

Preview removal with `qed uninstall --dry-run`. Run `qed uninstall` to remove
the managed CLI, skills and shell PATH blocks. Use `qed uninstall --purge`
to also remove the managed Lean base and backups.

[Documentation index](README.md) · [Direct CLI workflow](../README.md#direct-cli-workflow)
