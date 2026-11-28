# Verified ledger

Only `qed ledger add` and `qed ledger exclude` write to this file. Every entry below compiled in a clean
build and passed the zero-cheating audit (no `sorryAx`, standard axioms only) at
the recorded statement fingerprint. Provers may use these lemmas without
re-proving them: `import` the listed module.

Anything not listed here is a conjecture, however convincing its prose.

## Excluded (dead ends established by a counterexample)

<!-- Written by `qed ledger exclude --claim "..." --evidence falsify/NNN-*.json`. -->

## Verified lemmas

