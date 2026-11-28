# QED audit report — ACCEPTED

- Project: `lean`
- Lean toolchain: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0 (fc4f59e577fe)`
- Time: 2026-11-28T04:03:32-0800 (26.9s)

| Check | Result | Details |
| --- | --- | --- |
| `source_scan` | PASS | 1 file(s) scanned, no forbidden constructs |
| `build` | PASS | clean `lake build` of 1 module(s) succeeded in 8.1s |
| `kernel_sorry` | PASS | no audited declaration depends on sorryAx |
| `axioms` | PASS | only standard axioms (propext, Classical.choice, Quot.sound) are used |
| `statement_integrity` | PASS | targets are theorems (lock check disabled: --no-lock) |
| `kernel_replay` | PASS | leanchecker replayed 1 module(s) in a fresh kernel |

## Target `Research.partition_bound`

- Kind: theorem
- Module: `Research`
- Statement fingerprint: `sha256:7e6bc356e216df33868642af86098b1e59a4a510b90fe043b1f169869b8d93b7`
- Locked fingerprint: `n/a`

```lean
∀ {X : Type u_1} {Y : Type u_2} [Fintype X] [inst : Fintype Y] {k : ℕ} (M : Matrix X Y ℝ),
  (∀ (x : X) (y : Y), M x y = 0 ∨ M x y = 1) →
    ∀ (A : Fin k → Set X) (B : Fin k → Set Y),
      {p | M p.1 p.2 = 1} = ⋃ i, A i ×ˢ B i → (Pairwise fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) → M.rank ≤ k
```

Raw `#print axioms` output:

```
'Research.partition_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.cover_bound_fails`

- Kind: theorem
- Module: `Research`
- Statement fingerprint: `sha256:4d95ee78660e5ef7c8badc788425168f4c4aee0827695aafaf0a0e7d1d73245e`
- Locked fingerprint: `n/a`

```lean
∃ M A B,
  (∀ (x y : Fin 3), M x y = 0 ∨ M x y = 1) ∧
    (∀ (i : Fin 2), ∀ x ∈ A i, ∀ y ∈ B i, M x y = 1) ∧ {p | M p.1 p.2 = 1} = ⋃ i, A i ×ˢ B i ∧ ¬M.rank ≤ 2
```

Raw `#print axioms` output:

```
'Research.cover_bound_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.card_distinct_rows_le`

- Kind: theorem
- Module: `Research`
- Statement fingerprint: `sha256:0649a65f68f581757c698d62c5d3d912078bfa433ba9ffeeb2caa2bcdc6f3050`
- Locked fingerprint: `n/a`

```lean
∀ {X : Type u_1} {Y : Type u_2} [inst : Fintype Y] (M : Matrix X Y ℝ),
  (∀ (x : X) (y : Y), M x y = 0 ∨ M x y = 1) → (Set.range M.row).ncard ≤ 2 ^ M.rank
```

Raw `#print axioms` output:

```
'Research.card_distinct_rows_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.rank_splitting`

- Kind: theorem
- Module: `Research`
- Statement fingerprint: `sha256:555b1ebf3c45340c2fb9b033a3983ef9f205ef3c0602dfdb541d11f215196f1b`
- Locked fingerprint: `n/a`

```lean
∀ {X : Type u_1} {Y : Type u_2} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : DecidableEq X]
  [inst_3 : DecidableEq Y] (M : Matrix X Y ℝ),
  (∀ (x : X) (y : Y), M x y = 0 ∨ M x y = 1) →
    ∀ (A : Finset X) (B : Finset Y),
      A.Nonempty →
        B.Nonempty →
          ∀ (c : ℝ),
            c = 0 ∨ c = 1 →
              (∀ x ∈ A, ∀ y ∈ B, M x y = c) →
                (Research.restrict M A Bᶜ).rank + (Research.restrict M Aᶜ B).rank ≤ M.rank + 1
```

Raw `#print axioms` output:

```
'Research.rank_splitting' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.plus_one_needed`

- Kind: theorem
- Module: `Research`
- Statement fingerprint: `sha256:934fcf14da31b99c2066ed5742d03053690eb1f6f69d3e07ec19075c6728531c`
- Locked fingerprint: `n/a`

```lean
∃ M A B,
  (∀ (x y : Fin 2), M x y = 0 ∨ M x y = 1) ∧
    A.Nonempty ∧
      B.Nonempty ∧
        (∀ x ∈ A, ∀ y ∈ B, M x y = 1) ∧
          (Research.restrict M A Bᶜ).rank + (Research.restrict M Aᶜ B).rank = M.rank + 1 ∧
            ¬(Research.restrict M A Bᶜ).rank + (Research.restrict M Aᶜ B).rank ≤ M.rank
```

Raw `#print axioms` output:

```
'Research.plus_one_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.rank_splitting_zero`

- Kind: theorem
- Module: `Research`
- Statement fingerprint: `sha256:9ab5e05d50d119c845431d28d7f52f7fbf28d8b50358840726ca85b6b54b4815`
- Locked fingerprint: `n/a`

```lean
∀ {X : Type u_1} {Y : Type u_2} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : DecidableEq X]
  [inst_3 : DecidableEq Y] (M : Matrix X Y ℝ) (A : Finset X) (B : Finset Y),
  (∀ x ∈ A, ∀ y ∈ B, M x y = 0) → (Research.restrict M A Bᶜ).rank + (Research.restrict M Aᶜ B).rank ≤ M.rank
```

Raw `#print axioms` output:

```
'Research.rank_splitting_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```
