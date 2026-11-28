# Record of attempts

Append-only. One entry per attempt, grouped by the direction it served. Failed
attempts are the most valuable entries: write down *why* they failed so that no
later prover repeats them.

<!-- Entry format:

## R<round>-<prover> — <direction>
- Attempt: attempts/R1-A.md
- Method: one or two sentences
- Outcome: accepted | rejected | partial
- Killed by: the specific objection (verifier verdict, `qed falsify` counterexample, `qed audit` check + error category)
- Salvaged: lemmas promoted to the ledger, if any
-->

## R0-formalize — formalize the target statements
- Attempt: attempts/R0-formalize.md
- Method: explicit finite sums over arbitrary nonempty Fintype index types; max as `Finset.sup'`; no Matrix/stdSimplex (deprecated in this Mathlib).
- Outcome: accepted (verdicts/R0-formalize.md), statements locked.
- Verifier disclosure: claim (a) is a pure existence statement and therefore also follows from Nash's theorem without the kite hypothesis; the locked theorem does not by itself certify the constructive best-response mixing. Follow-up direction opened: an explicit-witness lemma from which `kite_mixing` follows.

## R0-falsify — look for counterexamples before proving
- Attempt: attempts/R0-falsify.md (24 exact-arithmetic runs, falsify/001..024)
- Method: rational grids for (b), (c); exhaustive 2x2 and random games up to 3x3 for (a).
- Outcome: (a), (b), (c) as stated survived. Six neighbouring claims refuted and excluded in the ledger.
- Note: literal (a) is implied by Nash's theorem; on the 2,002 sampled points of a two-parameter family, the kite coincided with the region where one-sided best-response mixing succeeds (falsify/024; a sampled observation, not a theorem).

## R1-A — establish welfare_cap and welfare_cap_sharp
- Attempt: attempts/R1-A.md (briefing: briefings/R1-A.md)
- Method: case split on the max; explicit witness Y = 1, X = 1 − r/(1−r) − min(ε/2, 1 − r/(1−r)).
- Outcome: accepted by `qed audit` (verdicts/final/audit.md); prose verdict: verdicts/R1-A.md.
- Salvaged: welfareHyp_sum, welfare_cap_of_le_half, one_sub_div_pos, welfareHyp_witness, welfare_cap_sharp_witness (ledger).
- Process incident: `qed ledger add` refused three times with "lake build failed" on unchanged sources — concurrent audits by two provers deleted each other's build outputs. Fixed in the tool (audits and ledger writes are now serialized by a file lock).

## R1-B — establish kite_mixing through an explicit witness
- Attempt: attempts/R1-B.md (briefing: briefings/R1-B.md)
- Method: `kiteWitness`: keep (x, y) if both regrets ≤ s; otherwise the player with regret r > s keeps weight s/r on the old strategy and puts 1 − s/r on a pure best response.
- Outcome: accepted by `qed audit`; prose verdict: verdicts/R1-B.md.
- Salvaged: kite_scalar, kite_row_mix, kite_col_mix, kite_mixing_explicit (ledger).
- Reported unused hypotheses of the locked statement: s < 1/2; the nonnegativity conjuncts of the kite.

## R1-cross — orchestrator corrections after verdicts/R1-cross.md
- The ledger exclusion for falsify/030 named the wrong kite inequality (orchestrator error); re-recorded with the correct one.
- The sampled observation of falsify/024 was recorded as fact in R0-falsify; reworded above.
- Open disagreement kept on file: verdicts/R0-formalize.md says the lower bounds on X, Y are used in (b); the ledger lemma `welfare_cap_of_le_half` shows only the upper bounds are.
- Not done by anyone in this run: comparison with the source paper (it could not be retrieved); fidelity is to problem.md only.
