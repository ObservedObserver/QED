# Example runs

Everything in this directory was produced by real, unedited runs on Apple-silicon Macs
with Lean `v4.36.0` and Mathlib `v4.36.0`. Each Lean project here can be re-checked with:

```bash
qed link examples/shifted-lonely-runner-k4/lean   # reuse the Mathlib that `qed setup` installed
qed audit --project examples/shifted-lonely-runner-k4/lean
```

(or, without QED: `lake exe cache get && lake build` inside the project, then `#print axioms`).

## Recent theorem: Shifted Lonely Runner for $k = 4$ (`shifted-lonely-runner-k4/`)

Target: the **Shifted Lonely Runner Conjecture for 4 moving runners** (5 runners total,
proved in June 2025 by Alcántara, Criado, and Santos, [arXiv:2506.13379](https://arxiv.org/abs/2506.13379)):
for any 4 distinct positive integer speeds $v_0, v_1, v_2, v_3$ and any 4 real initial shifts
$s_0, s_1, s_2, s_3 \in \mathbb{R}$, there exists $t \in \mathbb{R}$ such that every runner stays at
distance at least $1/5$ from the nearest integer. Not present in Mathlib.

- **Environment**: Apple M4 Max (64 GB), Codex CLI using the `qed-research` skill, partial Mathlib cache (`Mathlib.Tactic` only).
- **Wall-clock**: 40 min (single round) to `ACCEPTED`.
- **Lean proof**: 28 modules, 11,813 lines, clean build in **138.3 s**, zero warnings.
- **Audit (`verdicts/final/audit.md`)**: **6/6 PASS** — `source_scan`, clean `build`, zero `sorryAx`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), locked SHA-256 statement fingerprint match, and **27/27 modules replayed by `leanchecker` in a fresh kernel**.
- **Workspace artifacts**: literature briefing (`briefings/literature.md`), 17 logged counterexample/boundary checks (`falsify/`), 1 excluded stronger-radius dead end ($21/100$ refuted at speeds $(1,2,3,4)$), and 4 intermediate lemmas admitted to `verified_ledger.md`.

Note: this directory contains the verified QED run alone (it is a showcase of end-to-end local
formalization, not a cross-harness benchmark).

## Three-way comparison: the kite lemma (`kite-lemma/`)

Produced with Claude Code on 2026-11-28. The same problem statement (`problem.md`) was given
to three setups using the same model:

| Setup | Tools |
| --- | --- |
| **single shot** | one prompt, one answer; no shell, no compiler, no iteration |
| **plain agent** | a coding agent with a shell and a working Lean + Mathlib project; no QED CLI, no QED skills |
| **QED** | the `qed-research` skill: orchestrator + role subagents, `qed falsify / search / lock / audit / ledger / paper` |

Every result, including the controls', was judged by `qed audit`.

Three claims about approximate Nash equilibria in bimatrix games: a mixing lemma, a
welfare inequality, and the sharpness of its constant.

| | single shot | plain agent | QED |
| --- | --- | --- | --- |
| Lean proof passes `qed audit` (no sorry, standard axioms, kernel replay) | **yes** ¹ | **yes** | **yes** |
| Wall-clock time | 12.8 min | 3.2 min | 32 min to ACCEPTED, 54 min incl. paper |
| Model tokens (as reported by the host, all subagents) | 158 k | 96 k | ≈ 1.47 M (12 role runs) |
| Compiler runs by the prover | 0 | 1 | many |
| Statement fixed and fingerprinted *before* proving | no | no | yes (`qed lock`) |
| Statement reviewed by someone other than its author | no | no | yes (`verdicts/R0-formalize.md`) |
| Noticed that claim (a), as literally stated, already follows from Nash's theorem | no | no | yes → added and proved an explicit-witness theorem |
| Neighbouring claims tested and refuted with exact counterexamples | 0 | 0 | 7 (30 logged runs, `falsify/`) |
| Reusable lemmas admitted to a verified ledger | – | – | 9 |
| Write-up | prose in the answer | prose in the answer | 28-page PDF with generated audit appendix (`qed-run/paper/paper.pdf`) |

¹ The single-shot answer began with `import Mathlib`. The test machine holds only part of
the Mathlib cache, so that line was replaced by the list of cached modules; nothing else
was changed (`control-single-shot/original.lean` is the verbatim answer).

**The honest headline: the harness was not needed to get a correct, sorry-free Lean proof
of this lemma.** A current frontier model does that on its own, even without compiling.
Neither control cheated, weakened the statement, or misreported its status.

What the QED run added is of a different kind:

- *Trust without re-reading.* The plain agent's "done, no sorry" was true, but the only
  way to know was to audit it. With QED the statement was locked first and the final
  verdict is a machine report.
- *A sharper result.* The adversarial review of the formal statement found that the
  existence claim is weak; the run then proved `kite_mixing_explicit`, which names the
  equilibrium, and showed by counterexample that this stronger statement really needs the
  kite hypothesis.
- *A map of what is false nearby*: the bound fails for `r > 1/2`, with constant `2 − 2r`,
  with a non-strict hypothesis, and for `X, Y > 1`; one-sided mixing fails on the triangle
  `r1 + r2 ≤ 2s` and for payoffs in `[0, 2]`.
- *Disclosure.* The paper states which hypotheses the proofs never use and that the source
  paper could not be retrieved for comparison.

It cost roughly 15× the tokens and 10× the time of the plain agent.

Mistakes made during the QED run are kept in the record rather than cleaned up: the cross
verifier caught the orchestrator recording an excluded claim with the wrong inequality
(`verdicts/R1-cross.md`), and parallel `qed ledger add` calls raced until the tool was fixed.

## Ceiling test: edge reconstruction at linear density (`edge-reconstruction-ceiling/`)

Target: every graph on n ≥ 4 vertices with at least 1000·n edges is edge-reconstructible
(the main theorem of a 47-page paper). Budget: one round.

| | plain agent | QED (one round) |
| --- | --- | --- |
| Target proved | no | no |
| Claimed to be proved | no — stopped after ~1 min and said so | no — `qed audit`: REJECTED (`kernel_sorry`) |
| What is machine-checked | a definition of the claim; the vacuous range n ≤ 2000 | locked target statement; the target for n ≤ 2001 (the first non-vacuous case, K₂₀₀₁); 20 ledger lemmas incl. a kernel-checked counterexample showing the density hypothesis is needed |
| Left for the next attempt | a file | `record.md` (what was tried, what blocks), verified ledger, falsify logs |

Both stopped honestly. The difference is what remains on disk.

## Pilots (`pilots/`)

Two further problems were given to the plain agent only, to find where it would start to
fail. It did not:

| Problem | Result | Time | Tokens |
| --- | --- | --- | --- |
| Müller's theorem: m ≥ n·log₂ n edges ⇒ edge-reconstructible (`pilots/muller/`) | complete, audit ACCEPTED, 359 lines | 10.4 min | 113 k |
| Five rank lemmas for Boolean matrices, two of them "decide" questions (`pilots/rank-lemmas/`) | complete, audit ACCEPTED, 338 lines | 12.7 min | 122 k |

These were audited with `--no-lock`: their statements were written by the same agent that
proved them and were not independently reviewed for faithfulness.

## Limits of this comparison

One model, one machine, one run per cell; no variance estimate. The controls and the QED
run were scored by the tool under test. Token counts are the host's per-subagent totals
and exclude the orchestrator. The source papers were not consulted by any agent; fidelity
is to the `problem.md` files only.
