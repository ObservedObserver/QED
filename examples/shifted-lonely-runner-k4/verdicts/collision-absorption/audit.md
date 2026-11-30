# QED audit report — ACCEPTED

- Project: `qed-collision-audit.Je5zvc`
- Lean toolchain: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0 (fc4f59e577fe)`
- Time: 2026-11-29T13:09:43-0800 (17.4s)

| Check | Result | Details |
| --- | --- | --- |
| `source_scan` | PASS | 2 module(s) in the targets' import closure are clean |
| `build` | PASS | clean `lake build` of 3 module(s) succeeded in 6.4s |
| `kernel_sorry` | PASS | no audited declaration depends on sorryAx |
| `axioms` | PASS | only standard axioms (propext, Classical.choice, Quot.sound) are used |
| `statement_integrity` | PASS | targets are theorems (lock check disabled: --no-lock) |
| `kernel_replay` | PASS | leanchecker replayed 2 module(s) in a fresh kernel |

## Target `Research.shifted_of_cyclic_except_zero`

- Kind: theorem
- Module: `Research.CollisionAbsorption`
- Statement fingerprint: `sha256:42677ac6d83fcd8f499df23cc13e44eea5604e8efac8d95baed038ceaac81815`
- Locked fingerprint: `n/a`

```lean
∀ (p : ℕ) [NeZero p] (v : Fin 4 → ℕ) (i : Fin 4),
  0 < v i →
    ↑(v i) = 0 →
      Research.CyclicCoverageExcept p (fun j => ↑(v j)) i →
        ∀ (s : Fin 4 → ℝ), ∃ t, ∀ (j : Fin 4) (m : ℤ), 1 / 5 ≤ |t * ↑(v j) + s j - ↑m|
```

Raw `#print axioms` output:

```
'Research.shifted_of_cyclic_except_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.shifted_of_cyclic_except_signed`

- Kind: theorem
- Module: `Research.CollisionAbsorption`
- Statement fingerprint: `sha256:52ce096c9647cc9c82c5a3edd616fdb7b09b21e1855859c23c94d69fd08f5675`
- Locked fingerprint: `n/a`

```lean
∀ (p : ℕ) [NeZero p] (v : Fin 4 → ℕ),
  (∀ (j : Fin 4), 0 < v j) →
    Function.Injective v →
      ∀ (i j : Fin 4),
        j ≠ i →
          ∀ (sign : ℤ),
            sign = 1 ∨ sign = -1 →
              ↑(v i) = ↑sign * ↑(v j) →
                Research.CyclicCoverageExcept p (fun a => ↑(v a)) i →
                  ∀ (s : Fin 4 → ℝ), ∃ t, ∀ (a : Fin 4) (m : ℤ), 1 / 5 ≤ |t * ↑(v a) + s a - ↑m|
```

Raw `#print axioms` output:

```
'Research.shifted_of_cyclic_except_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
```
