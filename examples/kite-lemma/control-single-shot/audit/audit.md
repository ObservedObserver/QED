# QED audit report — ACCEPTED

- Project: `lean`
- Lean toolchain: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0 (fc4f59e577fe)`
- Time: 2026-11-28T04:02:23-0800 (24.8s)

| Check | Result | Details |
| --- | --- | --- |
| `source_scan` | PASS | 1 file(s) scanned, no forbidden constructs |
| `build` | PASS | clean `lake build` of 1 module(s) succeeded in 8.5s |
| `kernel_sorry` | PASS | no audited declaration depends on sorryAx |
| `axioms` | PASS | only standard axioms (propext, Classical.choice, Quot.sound) are used |
| `statement_integrity` | PASS | targets are theorems (lock check disabled: --no-lock) |
| `kernel_replay` | PASS | leanchecker replayed 1 module(s) in a fresh kernel |

## Target `KiteLemma.kite_mixing`

- Kind: theorem
- Module: `Research`
- Statement fingerprint: `sha256:6936db51203288f9b99d2a7da857f7add18099fc896e75425ba3aeedbd4d12b6`
- Locked fingerprint: `n/a`

```lean
∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι] [inst_1 : Fintype κ] [inst_2 : Nonempty ι] [inst_3 : Nonempty κ]
  {s : ℝ},
  0 < s →
    s < 1 / 2 →
      ∀ (R C : Matrix ι κ ℝ),
        (∀ (i : ι) (j : κ), 0 ≤ R i j ∧ R i j ≤ 1) →
          (∀ (i : ι) (j : κ), 0 ≤ C i j ∧ C i j ≤ 1) →
            ∀ (x : ι → ℝ) (y : κ → ℝ),
              KiteLemma.IsMixed x →
                KiteLemma.IsMixed y →
                  KiteLemma.InKite s (KiteLemma.rowRegret R x y) (KiteLemma.colRegret C x y) →
                    ∃ x' y', KiteLemma.IsApproxNash s R C x' y'
```

Raw `#print axioms` output:

```
'KiteLemma.kite_mixing' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `KiteLemma.welfare_cap`

- Kind: theorem
- Module: `Research`
- Statement fingerprint: `sha256:5f7f290ba679a9cd698b0152d68a27dce356e8e2bc59c781db52c058130a6227`
- Locked fingerprint: `n/a`

```lean
∀ {r X Y : ℝ},
  0 < r →
    r < 1 / 2 →
      0 ≤ X →
        X ≤ 1 →
          0 ≤ Y →
            Y ≤ 1 →
              max ((1 - r) * (1 - X) + r * (1 - Y)) (r * (1 - X) + (1 - r) * (1 - Y)) > r → X + Y < 2 - r / (1 - r)
```

Raw `#print axioms` output:

```
'KiteLemma.welfare_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `KiteLemma.welfare_cap_sharp`

- Kind: theorem
- Module: `Research`
- Statement fingerprint: `sha256:365c1400bf0bf7b417b05ec3f57a938f07b65a398ff4db4213d53e28e6f79236`
- Locked fingerprint: `n/a`

```lean
∀ {r ε : ℝ},
  0 < r →
    r < 1 / 2 →
      0 < ε →
        ∃ X Y,
          0 ≤ X ∧
            X ≤ 1 ∧
              0 ≤ Y ∧
                Y ≤ 1 ∧
                  max ((1 - r) * (1 - X) + r * (1 - Y)) (r * (1 - X) + (1 - r) * (1 - Y)) > r ∧
                    X + Y > 2 - r / (1 - r) - ε
```

Raw `#print axioms` output:

```
'KiteLemma.welfare_cap_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```
