# QED audit report — ACCEPTED

- Project: `lean`
- Lean toolchain: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0 (fc4f59e577fe)`
- Time: 2026-11-28T03:42:32-0800 (28.1s)

| Check | Result | Details |
| --- | --- | --- |
| `source_scan` | PASS | 1 file(s) scanned, no forbidden constructs |
| `build` | PASS | clean `lake build` of 1 module(s) succeeded in 9.3s |
| `kernel_sorry` | PASS | no audited declaration depends on sorryAx |
| `axioms` | PASS | only standard axioms (propext, Classical.choice, Quot.sound) are used |
| `statement_integrity` | PASS | targets are theorems (lock check disabled: --no-lock) |
| `kernel_replay` | PASS | leanchecker replayed 1 module(s) in a fresh kernel |

## Target `Kite.kite_mixing`

- Kind: theorem
- Module: `Research`
- Statement fingerprint: `sha256:7981a85d62cbb5f873f0d979bbefb2288d7bdce0eb0d411ac5e2b20e20c3ede5`
- Locked fingerprint: `n/a`

```lean
∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι] [inst_1 : Fintype κ] [inst_2 : Nonempty ι] [inst_3 : Nonempty κ]
  (R C : Matrix ι κ ℝ),
  (∀ (i : ι) (j : κ), 0 ≤ R i j ∧ R i j ≤ 1) →
    (∀ (i : ι) (j : κ), 0 ≤ C i j ∧ C i j ≤ 1) →
      ∀ {s : ℝ},
        0 < s →
          s < 1 / 2 →
            ∀ {x : ι → ℝ} {y : κ → ℝ},
              Kite.IsStrategy x →
                Kite.IsStrategy y →
                  Kite.InKite s (Kite.regretRow R x y) (Kite.regretCol C x y) → ∃ x' y', Kite.IsApproxNash s R C x' y'
```

Raw `#print axioms` output:

```
'Kite.kite_mixing' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Kite.welfare_cap`

- Kind: theorem
- Module: `Research`
- Statement fingerprint: `sha256:096f29f9882b8fed4ad31948302c833a368a48062e7b805bfe4ed295f6e0d97b`
- Locked fingerprint: `n/a`

```lean
∀ {r X Y : ℝ},
  0 < r →
    r < 1 / 2 →
      X ∈ Set.Icc 0 1 →
        Y ∈ Set.Icc 0 1 →
          max ((1 - r) * (1 - X) + r * (1 - Y)) (r * (1 - X) + (1 - r) * (1 - Y)) > r → X + Y < 2 - r / (1 - r)
```

Raw `#print axioms` output:

```
'Kite.welfare_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Kite.welfare_cap_sharp`

- Kind: theorem
- Module: `Research`
- Statement fingerprint: `sha256:2cee378bf5774da0a29cdb3291ae469e2cc24a75d9a3d6db21e169da42f34600`
- Locked fingerprint: `n/a`

```lean
∀ {r ε : ℝ},
  0 < r →
    r < 1 / 2 →
      0 < ε →
        ∃ X Y,
          X ∈ Set.Icc 0 1 ∧
            Y ∈ Set.Icc 0 1 ∧
              max ((1 - r) * (1 - X) + r * (1 - Y)) (r * (1 - X) + (1 - r) * (1 - Y)) > r ∧ X + Y > 2 - r / (1 - r) - ε
```

Raw `#print axioms` output:

```
'Kite.welfare_cap_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```
