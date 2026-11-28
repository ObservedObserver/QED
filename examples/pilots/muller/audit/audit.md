# QED audit report — ACCEPTED

- Project: `lean`
- Lean toolchain: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0 (fc4f59e577fe)`
- Time: 2026-11-28T04:03:05-0800 (24.4s)

| Check | Result | Details |
| --- | --- | --- |
| `source_scan` | PASS | 1 file(s) scanned, no forbidden constructs |
| `build` | PASS | clean `lake build` of 1 module(s) succeeded in 8.2s |
| `kernel_sorry` | PASS | no audited declaration depends on sorryAx |
| `axioms` | PASS | only standard axioms (propext, Classical.choice, Quot.sound) are used |
| `statement_integrity` | PASS | targets are theorems (lock check disabled: --no-lock) |
| `kernel_replay` | PASS | leanchecker replayed 1 module(s) in a fresh kernel |

## Target `Research.muller_edge_reconstruction`

- Kind: theorem
- Module: `Research`
- Statement fingerprint: `sha256:4ea73d21596dc73b9d43abd3464b4336b25d5d2fd45faa4e036d874906057414`
- Locked fingerprint: `n/a`

```lean
∀ {V : Type u} [inst : Fintype V] (G : SimpleGraph V),
  4 ≤ Fintype.card V → Fintype.card V ^ Fintype.card V ≤ 2 ^ G.edgeSet.ncard → Research.EdgeReconstructible G
```

Raw `#print axioms` output:

```
'Research.muller_edge_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
```
