# QED audit report — ACCEPTED

- Project: `lean`
- Lean toolchain: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0 (fc4f59e577fe)`
- Time: 2026-11-29T13:30:12-0800 (312.7s)

| Check | Result | Details |
| --- | --- | --- |
| `source_scan` | PASS | 28 file(s) scanned, no forbidden constructs |
| `build` | PASS | clean `lake build` of 28 module(s) succeeded in 138.3s |
| `kernel_sorry` | PASS | no audited declaration depends on sorryAx |
| `axioms` | PASS | only standard axioms (propext, Classical.choice, Quot.sound) are used |
| `statement_integrity` | PASS | targets are theorems and match their locked statements |
| `kernel_replay` | PASS | leanchecker replayed 27 module(s) in a fresh kernel |

## Target `Research.shifted_lonely_runner_four`

- Kind: theorem
- Module: `Research.Main`
- Statement fingerprint: `sha256:317dc0b1ee310fb82e999f1617d7857f68c9e36eeca390adc9e4f67e7687586f`
- Locked fingerprint: `sha256:317dc0b1ee310fb82e999f1617d7857f68c9e36eeca390adc9e4f67e7687586f`

```lean
∀ (v : Fin 4 → ℕ),
  (∀ (i : Fin 4), 0 < v i) →
    Function.Injective v → ∀ (s : Fin 4 → ℝ), ∃ t, ∀ (i : Fin 4) (m : ℤ), 1 / 5 ≤ |t * ↑(v i) + s i - ↑m|
```

Raw `#print axioms` output:

```
'Research.shifted_lonely_runner_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```
