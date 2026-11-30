# QED audit report — ACCEPTED

- Project: `qed-plane-audit.uIYjrp`
- Lean toolchain: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0 (fc4f59e577fe)`
- Time: 2026-11-29T13:03:14-0800 (25.7s)

| Check | Result | Details |
| --- | --- | --- |
| `source_scan` | PASS | 3 module(s) in the targets' import closure are clean |
| `build` | PASS | clean `lake build` of 4 module(s) succeeded in 9.7s |
| `kernel_sorry` | PASS | no audited declaration depends on sorryAx |
| `axioms` | PASS | only standard axioms (propext, Classical.choice, Quot.sound) are used |
| `statement_integrity` | PASS | targets are theorems (lock check disabled: --no-lock) |
| `kernel_replay` | PASS | leanchecker replayed 3 module(s) in a fresh kernel |

## Target `Research.centeredPlane_of_planar_coverage`

- Kind: theorem
- Module: `Research.PlaneQuotient`
- Statement fingerprint: `sha256:f2259030cd079cf1f8c10e55464edd89985d1d09c2abc381fc1c625789b4e331`
- Locked fingerprint: `n/a`

```lean
∀ (v : Fin 4 → ℕ) (w : Fin 4 → ℤ) (r : ℝ),
  0 < v 0 →
    (¬∃ t, ∀ (i : Fin 4), ↑(w i) = t * ↑(v i)) →
      (∀ (a b : Fin 4 → ℤ),
          (∀ (p q : ℤ), ∃ z, Research.planeDotInt a z = p ∧ Research.planeDotInt b z = q) →
            (Research.planeDotInt a fun i => ↑(v i)) = 0 →
              (Research.planeDotInt b fun i => ↑(v i)) = 0 →
                ∀ (X Y : ℝ),
                  ∃ p q c,
                    (∀ (i : Fin 4), |c i| ≤ r) ∧ X - ↑p = Research.planeDot a c ∧ Y - ↑q = Research.planeDot b c) →
        Research.CenteredPlane v w r
```

Raw `#print axioms` output:

```
'Research.centeredPlane_of_planar_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.planar_coverage_of_permuted_zero_column_triple_123`

- Kind: theorem
- Module: `Research.PlaneTriple`
- Statement fingerprint: `sha256:b5ff101e91f75ee4d5e84520b95fc8abea1fb8db6db7ab58da2740706b16bca8`
- Locked fingerprint: `n/a`

```lean
∀ (a b : Fin 4 → ℤ) (v : Fin 4 → ℕ) (e : Fin 4 ≃ Fin 4) (k : ℕ),
  0 < k →
    0 < v (e 0) →
      a (e 3) = 0 →
        b (e 3) = 0 →
          (Research.planeDotInt a fun i => ↑(v i)) = 0 →
            (Research.planeDotInt b fun i => ↑(v i)) = 0 →
              (Research.planeMinor a b (e 1) (e 2)).natAbs = k →
                (Research.planeMinor a b (e 0) (e 2)).natAbs = 2 * k →
                  (Research.planeMinor a b (e 0) (e 1)).natAbs = 3 * k →
                    (∀ (p q : ℤ), ∃ z, Research.planeDotInt a z = p ∧ Research.planeDotInt b z = q) →
                      ∀ (X Y : ℝ),
                        ∃ p q c,
                          (∀ (i : Fin 4), |c i| ≤ 1 / 4) ∧
                            X - ↑p = Research.planeDot a c ∧ Y - ↑q = Research.planeDot b c
```

Raw `#print axioms` output:

```
'Research.planar_coverage_of_permuted_zero_column_triple_123' depends on axioms: [propext, Classical.choice, Quot.sound]
```
