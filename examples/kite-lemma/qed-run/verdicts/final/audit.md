# QED audit report — ACCEPTED

- Project: `lean`
- Lean toolchain: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0 (fc4f59e577fe)`
- Time: 2026-11-28T04:10:25-0800 (46.6s)

| Check | Result | Details |
| --- | --- | --- |
| `source_scan` | PASS | 5 file(s) scanned, no forbidden constructs |
| `build` | PASS | clean `lake build` of 5 module(s) succeeded in 10.3s |
| `kernel_sorry` | PASS | no audited declaration depends on sorryAx |
| `axioms` | PASS | only standard axioms (propext, Classical.choice, Quot.sound) are used |
| `statement_integrity` | PASS | targets are theorems and match their locked statements |
| `kernel_replay` | PASS | leanchecker replayed 4 module(s) in a fresh kernel |

## Target `Research.kite_mixing`

- Kind: theorem
- Module: `Research.Main`
- Statement fingerprint: `sha256:a56cb50095682ffc41138d5c3c292d3cc49a6a31b02bdc1628d74b9e483cf98a`
- Locked fingerprint: `sha256:a56cb50095682ffc41138d5c3c292d3cc49a6a31b02bdc1628d74b9e483cf98a`

```lean
∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι] [inst_1 : Nonempty ι] [inst_2 : Fintype κ] [inst_3 : Nonempty κ]
  (R C : ι → κ → ℝ),
  Research.IsPayoffMatrix R →
    Research.IsPayoffMatrix C →
      ∀ (s : ℝ),
        0 < s →
          s < 1 / 2 →
            ∀ (x : ι → ℝ) (y : κ → ℝ),
              Research.IsMixed x →
                Research.IsMixed y →
                  Research.InKite s (Research.f1 R x y) (Research.f2 C x y) → ∃ x' y', Research.IsApproxNash R C s x' y'
```

Raw `#print axioms` output:

```
'Research.kite_mixing' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.welfare_cap`

- Kind: theorem
- Module: `Research.Main`
- Statement fingerprint: `sha256:a1966c8be5decb4e474feb736bb200a8ca03780a72dd0b70e4a50a82ea3b3808`
- Locked fingerprint: `sha256:a1966c8be5decb4e474feb736bb200a8ca03780a72dd0b70e4a50a82ea3b3808`

```lean
∀ (r X Y : ℝ), 0 < r → r < 1 / 2 → 0 ≤ X → X ≤ 1 → 0 ≤ Y → Y ≤ 1 → Research.WelfareHyp r X Y → X + Y < 2 - r / (1 - r)
```

Raw `#print axioms` output:

```
'Research.welfare_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.welfare_cap_sharp`

- Kind: theorem
- Module: `Research.Main`
- Statement fingerprint: `sha256:278587c51f052759e5719b013abaf1c07d916cbd669ee14e79e48bf54a3c2837`
- Locked fingerprint: `sha256:278587c51f052759e5719b013abaf1c07d916cbd669ee14e79e48bf54a3c2837`

```lean
∀ (r : ℝ),
  0 < r →
    r < 1 / 2 →
      ∀ (ε : ℝ), 0 < ε → ∃ X Y, 0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ Y ∧ Y ≤ 1 ∧ Research.WelfareHyp r X Y ∧ 2 - r / (1 - r) - ε < X + Y
```

Raw `#print axioms` output:

```
'Research.welfare_cap_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```
