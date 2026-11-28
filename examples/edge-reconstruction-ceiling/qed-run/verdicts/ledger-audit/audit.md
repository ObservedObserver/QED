# QED audit report — ACCEPTED

- Project: `lean`
- Lean toolchain: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0 (fc4f59e577fe)`
- Time: 2026-11-28T04:28:31-0800 (39.3s)

| Check | Result | Details |
| --- | --- | --- |
| `source_scan` | PASS | 3 module(s) in the targets' import closure are clean |
| `build` | PASS | clean `lake build` of 5 module(s) succeeded in 7.7s |
| `kernel_sorry` | PASS | no audited declaration depends on sorryAx (1 unfinished declaration(s) elsewhere ignored: --targets-only) |
| `axioms` | PASS | only standard axioms (propext, Classical.choice, Quot.sound) are used |
| `statement_integrity` | PASS | targets are theorems (lock check disabled: --no-lock) |
| `kernel_replay` | PASS | leanchecker replayed 4 module(s) in a fresh kernel |

## Target `Research.edge_reconstruction_linear_density_of_card_le_2001`

- Kind: theorem
- Module: `Research.Range`
- Statement fingerprint: `sha256:bcd25099922344f11ad025db9d2fb911770631165ea9a81bf188b9b743e0adb0`
- Locked fingerprint: `n/a`

```lean
∀ {V : Type u} [Finite V] (G : SimpleGraph V),
  Nat.card V ≤ 2001 → 4 ≤ Nat.card V → 1000 * Nat.card V ≤ G.edgeSet.ncard → Research.EdgeReconstructible G
```

Raw `#print axioms` output:

```
'Research.edge_reconstruction_linear_density_of_card_le_2001' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.card_ge_2001_of_dense`

- Kind: theorem
- Module: `Research.Range`
- Statement fingerprint: `sha256:88f3cd8672fef5c36833ad3c65d8a57d27efc961768f59a5e0ee140be614ad8e`
- Locked fingerprint: `n/a`

```lean
∀ {V : Type u} [Finite V] (G : SimpleGraph V), 1 ≤ Nat.card V → 1000 * Nat.card V ≤ G.edgeSet.ncard → 2001 ≤ Nat.card V
```

Raw `#print axioms` output:

```
'Research.card_ge_2001_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.edgeReconstructible_of_choose_two_le_ncard`

- Kind: theorem
- Module: `Research.Range`
- Statement fingerprint: `sha256:782d336e3faf753236eaab5dd30178caee15dd962b28841f996b4c9c9df5f1f6`
- Locked fingerprint: `n/a`

```lean
∀ {V : Type u} [Finite V] (G : SimpleGraph V), (Nat.card V).choose 2 ≤ G.edgeSet.ncard → Research.EdgeReconstructible G
```

Raw `#print axioms` output:

```
'Research.edgeReconstructible_of_choose_two_le_ncard' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.EdgeHypomorphic.symm`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:e9fc42f4de984cd7aecb56bc4fd43541a60996e98a61d4f4736a28786997ceff`
- Locked fingerprint: `n/a`

```lean
∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, Research.EdgeHypomorphic G H → Research.EdgeHypomorphic H G
```

Raw `#print axioms` output:

```
'Research.EdgeHypomorphic.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.ncard_edgeSet_eq_of_iso`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:40ae6264a0187212e60ba221cf4ef3cefaae2d8dfdb5fefc940c284d0b7aa728`
- Locked fingerprint: `n/a`

```lean
∀ {V : Type u_1} {W : Type u_2} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H), G.edgeSet.ncard = H.edgeSet.ncard
```

Raw `#print axioms` output:

```
'Research.ncard_edgeSet_eq_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.ncard_edgeSet_deleteEdges_singleton`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:be24b050f49cf8b02c7d40c920e86638216272ea3b04c4c3cb88c43861521c69`
- Locked fingerprint: `n/a`

```lean
∀ {V : Type u_1} [Finite V] (G : SimpleGraph V) {e : Sym2 V},
  e ∈ G.edgeSet → (G.deleteEdges {e}).edgeSet.ncard + 1 = G.edgeSet.ncard
```

Raw `#print axioms` output:

```
'Research.ncard_edgeSet_deleteEdges_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.EdgeHypomorphic.of_iso`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:5d9533d7e2d98f0cee94102968fe86420a299bfecaf067cdb702e6c6a619b1aa`
- Locked fingerprint: `n/a`

```lean
∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H), Research.EdgeHypomorphic G H
```

Raw `#print axioms` output:

```
'Research.EdgeHypomorphic.of_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.edgeSet_ncard_le_choose_two`

- Kind: theorem
- Module: `Research.Range`
- Statement fingerprint: `sha256:f3c373a1d3cfd3b2103d59adf8b7e1553de25ac2281170dcc1749b04c1885a8c`
- Locked fingerprint: `n/a`

```lean
∀ {V : Type u} [Finite V] (G : SimpleGraph V), G.edgeSet.ncard ≤ (Nat.card V).choose 2
```

Raw `#print axioms` output:

```
'Research.edgeSet_ncard_le_choose_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.EdgeHypomorphic.refl`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:69b46e3d62368f69ec87ed1a55ee9302dfd0a162e00469f1366d29e5b48451c7`
- Locked fingerprint: `n/a`

```lean
∀ {V : Type u} (G : SimpleGraph V), Research.EdgeHypomorphic G G
```

Raw `#print axioms` output:

```
'Research.EdgeHypomorphic.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.eq_top_of_choose_two_le_ncard`

- Kind: theorem
- Module: `Research.Range`
- Statement fingerprint: `sha256:e1c869a3d4d3c8fd5a4a21b4f830bbe98448b725d737d00e125e5d06d35321da`
- Locked fingerprint: `n/a`

```lean
∀ {V : Type u} [Finite V] (G : SimpleGraph V), (Nat.card V).choose 2 ≤ G.edgeSet.ncard → G = ⊤
```

Raw `#print axioms` output:

```
'Research.eq_top_of_choose_two_le_ncard' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.EdgeHypomorphic.trans`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:6c28b1b24aa4f03da75bee8bf8f55a1fa6f5ee99380e8f0ee113234024e3a156`
- Locked fingerprint: `n/a`

```lean
∀ {U V W : Type u} {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W},
  Research.EdgeHypomorphic F G → Research.EdgeHypomorphic G H → Research.EdgeHypomorphic F H
```

Raw `#print axioms` output:

```
'Research.EdgeHypomorphic.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.EdgeHypomorphic.ncard_edgeSet_eq`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:e9178664d47c0b22f6006ee87ebb4f1e1791367fd4aa896b0b10582216998646`
- Locked fingerprint: `n/a`

```lean
∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W},
  Research.EdgeHypomorphic G H → G.edgeSet.ncard = H.edgeSet.ncard
```

Raw `#print axioms` output:

```
'Research.EdgeHypomorphic.ncard_edgeSet_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.EdgeReconstructible.of_iso`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:c492c2b7f88d162384773db5bc44e8e6ab188b20fc98e6d74f43ef0a0a923f53`
- Locked fingerprint: `n/a`

```lean
∀ {V V' : Type u} {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G ≃g G'),
  Research.EdgeReconstructible G → Research.EdgeReconstructible G'
```

Raw `#print axioms` output:

```
'Research.EdgeReconstructible.of_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.edgeReconstructible_bot`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:a350755e26a46a36a63e7e7765a4aca1070c63ca5c841fc307d1077d0b6a5873`
- Locked fingerprint: `n/a`

```lean
∀ {V : Type u} [Finite V], Research.EdgeReconstructible ⊥
```

Raw `#print axioms` output:

```
'Research.edgeReconstructible_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.ncard_edgeSet_le_choose_two`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:73b0bc50c459e97ec89f705201887a5a4b2210e08d11f893b7beb7fe4d369ba3`
- Locked fingerprint: `n/a`

```lean
∀ {V : Type u_1} [Finite V] (G : SimpleGraph V), G.edgeSet.ncard ≤ (Nat.card V).choose 2
```

Raw `#print axioms` output:

```
'Research.ncard_edgeSet_le_choose_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.card_ge_of_dense`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:dd886688fe15fdcd0ce43edae90262b557578d5759ec0e1fa9bde598f4ec4246`
- Locked fingerprint: `n/a`

```lean
∀ {V : Type u_1} [Finite V] (G : SimpleGraph V),
  1 ≤ Nat.card V → 1000 * Nat.card V ≤ G.edgeSet.ncard → 2001 ≤ Nat.card V
```

Raw `#print axioms` output:

```
'Research.card_ge_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.claw_edgeHypomorphic_triK1`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:3070be5d8fb55754c1b3a04ba308acc793b58b73e362b06cbfacebfad0b0bfd6`
- Locked fingerprint: `n/a`

```lean
Research.EdgeHypomorphic Research.claw Research.triK1
```

Raw `#print axioms` output:

```
'Research.claw_edgeHypomorphic_triK1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.claw_not_iso_triK1`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:10e1e189cadc43b5bf49ac1532673cf05cc0597ee851f84a180121a3ac7bbfdc`
- Locked fingerprint: `n/a`

```lean
¬Nonempty (Research.claw ≃g Research.triK1)
```

Raw `#print axioms` output:

```
'Research.claw_not_iso_triK1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.claw_not_edgeReconstructible`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:716029024ba98f7ba3860ede759f26885f70eadca501e3f5890fec6d1edf3ef5`
- Locked fingerprint: `n/a`

```lean
¬Research.EdgeReconstructible Research.claw
```

Raw `#print axioms` output:

```
'Research.claw_not_edgeReconstructible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Target `Research.not_forall_edgeReconstructible_of_four_le`

- Kind: theorem
- Module: `Research.Basics`
- Statement fingerprint: `sha256:11a0a18d8b75588c0ce2baec2c93b323e5e29b06d52b9e20646a246c3bbe0073`
- Locked fingerprint: `n/a`

```lean
¬∀ (V : Type) [Finite V] (G : SimpleGraph V), 4 ≤ Nat.card V → Research.EdgeReconstructible G
```

Raw `#print axioms` output:

```
'Research.not_forall_edgeReconstructible_of_four_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```
