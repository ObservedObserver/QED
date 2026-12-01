# QED documentation

| I want to… | Start here |
| --- | --- |
| See a proved bound, a counterexample and an unfinished theorem | [QED overview](../README.md) |
| Compare proof time and token use with a plain agent | [Kite lemma comparison](../README.md#when-is-qed-worth-the-overhead) |
| Install QED or choose a host | [Host guide and evidence matrix](hosts.md) |
| Check which hosts completed a live audit | [Host support matrix](hosts.md#host-support-matrix) |
| Use the CLI without a coding agent | [Direct CLI workflow](../README.md#direct-cli-workflow) |
| Work without parallel subagents | [Serial and separate-session review](hosts.md#hosts-without-parallel-subagents) |
| Find the launcher, fix a partial cache or remove an install | [Troubleshooting and lifecycle](hosts.md#troubleshooting-and-lifecycle) |
| Trace a proof attempt through the workspace | [Architecture](architecture.md) |
| See how parallel builds share RAM and cached imports | [Memory and build safety](architecture.md#memory-and-build-safety) |
| Interpret an audit verdict | [Audit contract](audit.md) |
| Understand what a statement lock protects | [Statement fingerprints](audit.md#statement-fingerprints) |
| Diagnose a failure from its JSON report | [Compiler errors](audit.md#compiler-errors) |
| Inspect the proofs, failed attempts and comparison runs | [Example runs](../examples/README.md) |

## Instructions loaded by the host

Each skill has its own entry point. You can also read these alongside a run.

| Task | Skill |
| --- | --- |
| Set up Lean, fetch cached imports and diagnose a failed smoke test | [Setup](../skills/qed-setup/SKILL.md) |
| Falsify a conjecture, lock the formal statement and audit the proof | [Research](../skills/qed-research/SKILL.md) |
| Turn an accepted project into a manuscript with an audit appendix | [Paper](../skills/qed-paper/SKILL.md) |

## Reading an archived result

Start with the run's `problem.md`. Compare the informal statement with the
locked Lean target before reading the proof. The final `audit.md` gives the
verdict, checks and axiom output. The JSON report is the machine-readable
record of the same audit.

For a partial result, consult `verified_ledger.md` for admitted lemmas and
excluded claims. The falsification log supplies the evidence for an exclusion.
Use `record.md` to find the failed attempts and the step that blocked the
target. [Example runs](../examples/README.md)
