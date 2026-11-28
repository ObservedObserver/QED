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

## R1-A — largest explicit range of vertex counts
- Attempt: attempts/R1-A.md
- Outcome: partial. Target restricted to n ≤ 2001 proved (vacuous for n ≤ 2000; K_2001 at n = 2001). 5 ledger lemmas.
- Obstruction: n ≥ 2002 needs genuine reconstruction arguments (Kelly-type counting, Lovász/Müller), none formalized.

## R1-B — small cases and basic lemmas
- Attempt: attempts/R1-B.md
- Outcome: partial. 15 ledger lemmas about the definitions; machine-checked counterexample (claw vs triangle + isolated vertex) showing the density hypothesis is needed; brute force over all graphs with n ≤ 6 (falsify/001).
- Killed by: brute force cannot reach the non-vacuous range (n ≥ 2001).

## Stop
- Budget for this run: one round. `qed audit` on the locked target: REJECTED (kernel_sorry), see verdicts/final/audit.md.
- State handed over: target unproved; ledger verified (20 lemmas, 1 excluded claim); the gap is every n ≥ 2002.
