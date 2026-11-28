# Verified ledger

Only `qed ledger add` and `qed ledger exclude` write to this file. Every entry below compiled in a clean
build and passed the zero-cheating audit (no `sorryAx`, standard axioms only) at
the recorded statement fingerprint. Provers may use these lemmas without
re-proving them: `import` the listed module.

Anything not listed here is a conjecture, however convincing its prose.

## Excluded (dead ends established by a counterexample)

- **False:** Every graph on n >= 4 vertices is edge-reconstructible (density hypothesis dropped): false, e.g. K_{1,3} vs K_3+K_1 and 2K_2 vs P_3+K_1 on 4 vertices, also with extra isolated vertices — counterexample `{"n": 4, "m": 2, "graphs": [[[0, 1], [0, 2]], [[0, 3], [1, 2]]]}` (`falsify/001-every-graph-n-4-edge-reconstructible-n-6.json`)

## Verified lemmas

### `Research.edge_reconstruction_linear_density_of_card_le_2001`

Locked target statement restricted to n <= 2001 vertices (vacuous for n<=2000; G complete for n=2001)

- Import: `import Research.Range`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:bcd25099922344f11ad025db9d2fb911770631165ea9a81bf188b9b743e0adb0`
- Verified: 2026-11-28T04:09:35-0800

```lean
∀ {V : Type u} [Finite V] (G : SimpleGraph V),
  Nat.card V ≤ 2001 → 4 ≤ Nat.card V → 1000 * Nat.card V ≤ G.edgeSet.ncard → Research.EdgeReconstructible G
```

### `Research.card_ge_2001_of_dense`

1000*n <= m with n >= 1 forces n >= 2001

- Import: `import Research.Range`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:88f3cd8672fef5c36833ad3c65d8a57d27efc961768f59a5e0ee140be614ad8e`
- Verified: 2026-11-28T04:10:33-0800

```lean
∀ {V : Type u} [Finite V] (G : SimpleGraph V), 1 ≤ Nat.card V → 1000 * Nat.card V ≤ G.edgeSet.ncard → 2001 ≤ Nat.card V
```

### `Research.edgeReconstructible_of_choose_two_le_ncard`

Complete graphs are edge-reconstructible (any n)

- Import: `import Research.Range`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:782d336e3faf753236eaab5dd30178caee15dd962b28841f996b4c9c9df5f1f6`
- Verified: 2026-11-28T04:11:25-0800

```lean
∀ {V : Type u} [Finite V] (G : SimpleGraph V), (Nat.card V).choose 2 ≤ G.edgeSet.ncard → Research.EdgeReconstructible G
```

### `Research.EdgeHypomorphic.symm`

Edge-hypomorphism is symmetric

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:e9fc42f4de984cd7aecb56bc4fd43541a60996e98a61d4f4736a28786997ceff`
- Verified: 2026-11-28T04:12:09-0800

```lean
∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, Research.EdgeHypomorphic G H → Research.EdgeHypomorphic H G
```

### `Research.ncard_edgeSet_eq_of_iso`

Isomorphic graphs have the same number of edges (Set.ncard of edgeSet)

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:40ae6264a0187212e60ba221cf4ef3cefaae2d8dfdb5fefc940c284d0b7aa728`
- Verified: 2026-11-28T04:14:05-0800

```lean
∀ {V : Type u_1} {W : Type u_2} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H), G.edgeSet.ncard = H.edgeSet.ncard
```

### `Research.ncard_edgeSet_deleteEdges_singleton`

Finite G, e an edge: |E(G-e)| + 1 = |E(G)|

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:be24b050f49cf8b02c7d40c920e86638216272ea3b04c4c3cb88c43861521c69`
- Verified: 2026-11-28T04:14:55-0800

```lean
∀ {V : Type u_1} [Finite V] (G : SimpleGraph V) {e : Sym2 V},
  e ∈ G.edgeSet → (G.deleteEdges {e}).edgeSet.ncard + 1 = G.edgeSet.ncard
```

### `Research.EdgeHypomorphic.of_iso`

Isomorphic graphs are edge-hypomorphic

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:5d9533d7e2d98f0cee94102968fe86420a299bfecaf067cdb702e6c6a619b1aa`
- Verified: 2026-11-28T04:15:39-0800

```lean
∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H), Research.EdgeHypomorphic G H
```

### `Research.edgeSet_ncard_le_choose_two`

A finite simple graph on n vertices has at most C(n,2) edges (Nat.card/ncard form)

- Import: `import Research.Range`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:f3c373a1d3cfd3b2103d59adf8b7e1553de25ac2281170dcc1749b04c1885a8c`
- Verified: 2026-11-28T04:16:22-0800

```lean
∀ {V : Type u} [Finite V] (G : SimpleGraph V), G.edgeSet.ncard ≤ (Nat.card V).choose 2
```

### `Research.EdgeHypomorphic.refl`

Edge-hypomorphism is reflexive

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:69b46e3d62368f69ec87ed1a55ee9302dfd0a162e00469f1366d29e5b48451c7`
- Verified: 2026-11-28T04:17:14-0800

```lean
∀ {V : Type u} (G : SimpleGraph V), Research.EdgeHypomorphic G G
```

### `Research.eq_top_of_choose_two_le_ncard`

A graph with >= C(n,2) edges is the complete graph

- Import: `import Research.Range`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:e1c869a3d4d3c8fd5a4a21b4f830bbe98448b725d737d00e125e5d06d35321da`
- Verified: 2026-11-28T04:17:55-0800

```lean
∀ {V : Type u} [Finite V] (G : SimpleGraph V), (Nat.card V).choose 2 ≤ G.edgeSet.ncard → G = ⊤
```

### `Research.EdgeHypomorphic.trans`

Edge-hypomorphism is transitive

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:6c28b1b24aa4f03da75bee8bf8f55a1fa6f5ee99380e8f0ee113234024e3a156`
- Verified: 2026-11-28T04:18:50-0800

```lean
∀ {U V W : Type u} {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W},
  Research.EdgeHypomorphic F G → Research.EdgeHypomorphic G H → Research.EdgeHypomorphic F H
```

### `Research.EdgeHypomorphic.ncard_edgeSet_eq`

Edge-hypomorphic graphs have the same number of edges

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:e9178664d47c0b22f6006ee87ebb4f1e1791367fd4aa896b0b10582216998646`
- Verified: 2026-11-28T04:19:37-0800

```lean
∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W},
  Research.EdgeHypomorphic G H → G.edgeSet.ncard = H.edgeSet.ncard
```

### `Research.EdgeReconstructible.of_iso`

Edge-reconstructibility is invariant under graph isomorphism

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:c492c2b7f88d162384773db5bc44e8e6ab188b20fc98e6d74f43ef0a0a923f53`
- Verified: 2026-11-28T04:20:25-0800

```lean
∀ {V V' : Type u} {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G ≃g G'),
  Research.EdgeReconstructible G → Research.EdgeReconstructible G'
```

### `Research.edgeReconstructible_bot`

The edgeless graph on a finite vertex type is edge-reconstructible

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:a350755e26a46a36a63e7e7765a4aca1070c63ca5c841fc307d1077d0b6a5873`
- Verified: 2026-11-28T04:21:05-0800

```lean
∀ {V : Type u} [Finite V], Research.EdgeReconstructible ⊥
```

### `Research.ncard_edgeSet_le_choose_two`

Finite simple graph: m <= C(n,2)

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:73b0bc50c459e97ec89f705201887a5a4b2210e08d11f893b7beb7fe4d369ba3`
- Verified: 2026-11-28T04:21:52-0800

```lean
∀ {V : Type u_1} [Finite V] (G : SimpleGraph V), G.edgeSet.ncard ≤ (Nat.card V).choose 2
```

### `Research.card_ge_of_dense`

n >= 1 and 1000*n <= m force n >= 2001 (target is vacuous for n <= 2000)

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:dd886688fe15fdcd0ce43edae90262b557578d5759ec0e1fa9bde598f4ec4246`
- Verified: 2026-11-28T04:22:34-0800

```lean
∀ {V : Type u_1} [Finite V] (G : SimpleGraph V),
  1 ≤ Nat.card V → 1000 * Nat.card V ≤ G.edgeSet.ncard → 2001 ≤ Nat.card V
```

### `Research.claw_edgeHypomorphic_triK1`

K_{1,3} and K_3+K_1 on Fin 4 are edge-hypomorphic (by decide)

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:3070be5d8fb55754c1b3a04ba308acc793b58b73e362b06cbfacebfad0b0bfd6`
- Verified: 2026-11-28T04:23:14-0800

```lean
Research.EdgeHypomorphic Research.claw Research.triK1
```

### `Research.claw_not_iso_triK1`

K_{1,3} is not isomorphic to K_3+K_1

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:10e1e189cadc43b5bf49ac1532673cf05cc0597ee851f84a180121a3ac7bbfdc`
- Verified: 2026-11-28T04:24:03-0800

```lean
¬Nonempty (Research.claw ≃g Research.triK1)
```

### `Research.claw_not_edgeReconstructible`

The claw K_{1,3} on Fin 4 is not edge-reconstructible

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:716029024ba98f7ba3860ede759f26885f70eadca501e3f5890fec6d1edf3ef5`
- Verified: 2026-11-28T04:25:01-0800

```lean
¬Research.EdgeReconstructible Research.claw
```

### `Research.not_forall_edgeReconstructible_of_four_le`

Target with density hypothesis dropped is false: not every finite graph with n >= 4 is edge-reconstructible

- Import: `import Research.Basics`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:11a0a18d8b75588c0ce2baec2c93b323e5e29b06d52b9e20646a246c3bbe0073`
- Verified: 2026-11-28T04:25:50-0800

```lean
¬∀ (V : Type) [Finite V] (G : SimpleGraph V), 4 ≤ Nat.card V → Research.EdgeReconstructible G
```
