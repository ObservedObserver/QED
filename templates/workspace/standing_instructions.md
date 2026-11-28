# Standing instructions

Maintained by the process advisor at the end of each round. Process only — no
mathematical opinions, no "this direction looks promising". Every prover and
verifier reads this file before starting.

## For provers

- Search before you cite: confirm every Mathlib name with `qed search --check` before relying on it.
- Test before you prove: run `qed falsify` on any new claim, strengthened bound or intermediate lemma.

## For verifiers

- Assume every step is wrong until justified and every cited lemma misquoted until checked.

## Recurring failure patterns

<!-- Added across rounds: "pattern — how to avoid it — first seen in R<n>". -->
