# QED audit report — ACCEPTED

- Project: `lean`
- Lean toolchain: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0 (fc4f59e577fe)`
- Time: 2026-11-28T04:11:09-0800 (44.5s)

| Check | Result | Details |
| --- | --- | --- |
| `source_scan` | PASS | 3 module(s) in the targets' import closure are clean |
| `build` | PASS | clean `lake build` of 5 module(s) succeeded in 10.2s |
| `kernel_sorry` | PASS | no audited declaration depends on sorryAx |
| `axioms` | PASS | only standard axioms (propext, Classical.choice, Quot.sound) are used |
| `statement_integrity` | PASS | targets are theorems (lock check disabled: --no-lock) |
| `kernel_replay` | PASS | leanchecker replayed 4 module(s) in a fresh kernel |

## Target `Research.welfareHyp_sum`

- Kind: theorem
- Module: `Research.WelfareCap`
- Statement fingerprint: `sha256:d4749e24bb0b303422bddf5c3158c1375569840d79b35382ead78ec38d13d8da`
- Locked fingerprint: `n/a`

```lean
∀ (r X Y : ℝ), r ≤ 1 / 2 → X ≤ 1 → Y ≤ 1 → Research.WelfareHyp r X Y → r < (1 - r) * (1 - X + (1 - Y))
```

Raw `#print axioms` output:

```
'Research.welfareHyp_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.welfare_cap_of_le_half`

- Kind: theorem
- Module: `Research.WelfareCap`
- Statement fingerprint: `sha256:19cfa80a36910de09396225d2f5835ad7a084f056734b88b2df60494842f653b`
- Locked fingerprint: `n/a`

```lean
∀ (r X Y : ℝ), r ≤ 1 / 2 → X ≤ 1 → Y ≤ 1 → Research.WelfareHyp r X Y → X + Y < 2 - r / (1 - r)
```

Raw `#print axioms` output:

```
'Research.welfare_cap_of_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.welfareHyp_witness`

- Kind: theorem
- Module: `Research.WelfareCap`
- Statement fingerprint: `sha256:0e900b9f2ee0ad1904dd01796234d44cd537c612d1a4af977fd83c5abd84469e`
- Locked fingerprint: `n/a`

```lean
∀ (r δ : ℝ), r < 1 → 0 < δ → Research.WelfareHyp r (1 - r / (1 - r) - δ) 1
```

Raw `#print axioms` output:

```
'Research.welfareHyp_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.kite_row_mix`

- Kind: theorem
- Module: `Research.Kite`
- Statement fingerprint: `sha256:f8a4a4150a0db99697625a130fd3f9b6fb99ca559d9f4adef61897b663939d53`
- Locked fingerprint: `n/a`

```lean
∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι] [inst_1 : Nonempty ι] [inst_2 : Fintype κ] [inst_3 : Nonempty κ]
  (R C : ι → κ → ℝ),
  Research.IsPayoffMatrix C →
    ∀ {s : ℝ},
      0 < s →
        ∀ {x : ι → ℝ} {y : κ → ℝ},
          Research.IsMixed x →
            Research.IsMixed y →
              ∀ {xh : ι → ℝ},
                Research.IsMixed xh →
                  (∀ (i : ι), Research.mulVecAt R y i ≤ Research.bilin xh R y) →
                    s < Research.f1 R x y →
                      (1 - s) * Research.f1 R x y + s * Research.f2 C x y ≤ s →
                        Research.IsApproxNash R C s (Research.mixv (s / Research.f1 R x y) x xh) y
```

Raw `#print axioms` output:

```
'Research.kite_row_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.welfare_cap_sharp_witness`

- Kind: theorem
- Module: `Research.WelfareCap`
- Statement fingerprint: `sha256:0ff60fb63cd10c8c25e98fff09ae37b818d8ddb9969e32c12771e136ff7f5b4d`
- Locked fingerprint: `n/a`

```lean
∀ (r : ℝ),
  0 < r →
    r < 1 / 2 →
      ∀ (ε : ℝ),
        0 < ε →
          0 ≤ 1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r)) ∧
            1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r)) ≤ 1 ∧
              Research.WelfareHyp r (1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r))) 1 ∧
                2 - r / (1 - r) - ε < 1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r)) + 1
```

Raw `#print axioms` output:

```
'Research.welfare_cap_sharp_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.one_sub_div_pos`

- Kind: theorem
- Module: `Research.WelfareCap`
- Statement fingerprint: `sha256:449afff8bc6ae849330315d83da91a819e5d8c6dcdbb0b9e0176e881accacf1c`
- Locked fingerprint: `n/a`

```lean
∀ (r : ℝ), 0 < r → r < 1 / 2 → 0 < 1 - r / (1 - r)
```

Raw `#print axioms` output:

```
'Research.one_sub_div_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.kite_mixing_explicit`

- Kind: theorem
- Module: `Research.Kite`
- Statement fingerprint: `sha256:d3f137bc5a806f977b1d9b53b4f0958f5c9c39706589decd56c2d61bd9556b8a`
- Locked fingerprint: `n/a`

```lean
∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι] [inst_1 : Nonempty ι] [inst_2 : Fintype κ] [inst_3 : Nonempty κ]
  (R C : ι → κ → ℝ),
  Research.IsPayoffMatrix R →
    Research.IsPayoffMatrix C →
      ∀ (s : ℝ),
        0 < s →
          ∀ (x : ι → ℝ) (y : κ → ℝ),
            Research.IsMixed x →
              Research.IsMixed y →
                Research.InKite s (Research.f1 R x y) (Research.f2 C x y) →
                  Research.IsApproxNash R C s (Research.kiteWitness R C s x y).1 (Research.kiteWitness R C s x y).2
```

Raw `#print axioms` output:

```
'Research.kite_mixing_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.kite_col_mix`

- Kind: theorem
- Module: `Research.Kite`
- Statement fingerprint: `sha256:372cea82bdbddd5ea8fda2ea7ab3575cd04bcdbac5fd5be1a5feea8691483799`
- Locked fingerprint: `n/a`

```lean
∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι] [inst_1 : Nonempty ι] [inst_2 : Fintype κ] [inst_3 : Nonempty κ]
  (R C : ι → κ → ℝ),
  Research.IsPayoffMatrix R →
    ∀ {s : ℝ},
      0 < s →
        ∀ {x : ι → ℝ} {y : κ → ℝ},
          Research.IsMixed x →
            Research.IsMixed y →
              ∀ {yh : κ → ℝ},
                Research.IsMixed yh →
                  (∀ (j : κ), Research.vecMulAt x C j ≤ Research.bilin x C yh) →
                    s < Research.f2 C x y →
                      s * Research.f1 R x y + (1 - s) * Research.f2 C x y ≤ s →
                        Research.IsApproxNash R C s x (Research.mixv (s / Research.f2 C x y) y yh)
```

Raw `#print axioms` output:

```
'Research.kite_col_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.kite_scalar`

- Kind: theorem
- Module: `Research.Kite`
- Statement fingerprint: `sha256:fce4adbb83a27551fbb6aff4104e130fe6e3f9cbc609f96d5ef517c27d873f01`
- Locked fingerprint: `n/a`

```lean
∀ {s r1 r2 : ℝ}, 0 < s → s < r1 → (1 - s) * r1 + s * r2 ≤ s → s / r1 * r2 + (1 - s / r1) ≤ s
```

Raw `#print axioms` output:

```
'Research.kite_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
```
