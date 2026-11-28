# QED audit report — REJECTED

- Project: `lean`
- Lean toolchain: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0 (fc4f59e577fe)`
- Time: 2026-11-28T04:27:52-0800 (45.6s)

| Check | Result | Details |
| --- | --- | --- |
| `source_scan` | **FAIL** | 1 forbidden construct(s) in sources |
| `build` | PASS | clean `lake build` of 5 module(s) succeeded in 11.9s |
| `kernel_sorry` | **FAIL** | target(s) depend on sorryAx: Research.edge_reconstruction_linear_density |
| `axioms` | PASS | only standard axioms (propext, Classical.choice, Quot.sound) are used |
| `statement_integrity` | PASS | targets are theorems and match their locked statements |
| `kernel_replay` | PASS | leanchecker replayed 4 module(s) in a fresh kernel |

## Target `Research.edge_reconstruction_linear_density`

- Kind: theorem
- Module: `Research.Main`
- Statement fingerprint: `sha256:c1d69deed768b49eaff5f9922db026837481fcc449627050d6cc2481a976f6f8`
- Locked fingerprint: `sha256:c1d69deed768b49eaff5f9922db026837481fcc449627050d6cc2481a976f6f8`

```lean
∀ {V : Type u} [Finite V] (G : SimpleGraph V),
  4 ≤ Nat.card V → 1000 * Nat.card V ≤ G.edgeSet.ncard → Research.EdgeReconstructible G
```

Raw `#print axioms` output:

```
'Research.edge_reconstruction_linear_density' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```
