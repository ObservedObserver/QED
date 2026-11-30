# QED audit report — ACCEPTED

- Project: `qed-plane-audit.uIYjrp`
- Lean toolchain: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0 (fc4f59e577fe)`
- Time: 2026-11-29T13:06:37-0800 (34.5s)

| Check | Result | Details |
| --- | --- | --- |
| `source_scan` | PASS | 5 module(s) in the targets' import closure are clean |
| `build` | PASS | clean `lake build` of 6 module(s) succeeded in 10.6s |
| `kernel_sorry` | PASS | no audited declaration depends on sorryAx |
| `axioms` | PASS | only standard axioms (propext, Classical.choice, Quot.sound) are used |
| `statement_integrity` | PASS | targets are theorems (lock check disabled: --no-lock) |
| `kernel_replay` | PASS | leanchecker replayed 5 module(s) in a fresh kernel |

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

## Target `Research.planar_coverage_of_zero_column`

- Kind: theorem
- Module: `Research.PlaneZeroColumn`
- Statement fingerprint: `sha256:43846039015f3fefb735a15ee15c3a69870cac406e0e70fd9b2d80152c8a17c9`
- Locked fingerprint: `n/a`

```lean
∀ (a b : Fin 4 → ℤ) (v : Fin 4 → ℕ) (l : Fin 4),
  (∀ (i : Fin 4), 0 < v i) →
    Function.Injective v →
      a l = 0 →
        b l = 0 →
          (Research.planeDotInt a fun i => ↑(v i)) = 0 →
            (Research.planeDotInt b fun i => ↑(v i)) = 0 →
              (∀ (p q : ℤ), ∃ z, Research.planeDotInt a z = p ∧ Research.planeDotInt b z = q) →
                (∀ (e : Fin 4 ≃ Fin 4),
                    e 3 = l →
                      have g := fun i => (a i, b i);
                      have A := |Research.planarMinor g (e 0) (e 1)|;
                      have B := |Research.planarMinor g (e 0) (e 2)|;
                      have D := |Research.planarMinor g (e 1) (e 2)|;
                      0 < A →
                        A ≤ B →
                          B ≤ D →
                            2 * A * B + 2 * D ≤ (A + B) * D →
                              ∀ (X Y : ℝ),
                                ∃ p q c,
                                  (∀ (i : Fin 4), |c i| ≤ 1 / 4) ∧
                                    X - ↑p = Research.planeDot a c ∧ Y - ↑q = Research.planeDot b c) →
                  ∀ (X Y : ℝ),
                    ∃ p q c,
                      (∀ (i : Fin 4), |c i| ≤ 1 / 4) ∧ X - ↑p = Research.planeDot a c ∧ Y - ↑q = Research.planeDot b c
```

Raw `#print axioms` output:

```
'Research.planar_coverage_of_zero_column' depends on axioms: [propext, Classical.choice, Quot.sound]
```
