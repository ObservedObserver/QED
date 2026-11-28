# Briefing R1-B — explicit-witness route to `Research.kite_mixing`
Selection of prior material only; observations, not proof advice.

## Direction
Establish the locked theorem `Research.kite_mixing` (claim (a)) in Lean, by way of an explicit-witness lemma
`Research.kite_mixing_explicit` that names the equilibrium profile produced from (x, y), so that the formal
result certifies a construction and not only existence. Origin: verdicts/R0-formalize.md disclosure 1 and
record.md (R0-formalize): the locked statement is pure existence, hence also true by Nash's theorem without the
kite hypothesis; the follow-up direction is an explicit lemma "from which `kite_mixing` follows".
`kite_mixing_explicit` does not exist yet and is not locked; only the three targets in lean/qed-lock.json are.
Locked `kite_mixing` fingerprint: sha256:a56cb500…3cf98a (statement and definitions must not change).

## Ledger
- Verified lemmas: none. Nothing can be imported from the ledger; all of (a) is currently `sorry` in Main.lean.
- Excluded claims relevant to (a) (ledger "Excluded" section):
  - One-sided best-response mixing reaches an s-NE from the triangle r1 + r2 ≤ 2s: FALSE (falsify/015; hand-built
    family for every tested s in falsify/022: R=[[0,0],[2s,1]], C=[[1,1],[0,1]], x=y=e1, regrets (2s,0)).
  - One-sided best-response mixing works for payoffs in [0,2]: FALSE (falsify/018; family falsify/023:
    R=[[0,0],[s/(1−s),2]], C=[[2,2],[0,2]], x=y=e1, regrets (s/(1−s),0) ∈ K_s).

## What earlier work established (observations, exact rational arithmetic, games ≤ 3×3; evidence, not proof)
- attempts/R0-falsify.md rows 12–13 (falsify/012, 013; helper `construction` in falsify/kitelib.py:72): for regret
  pairs in K_s, 0 failures in ~3.4M region hits of the following candidates: (x, y) itself when both regrets ≤ s
  ("self", ~2.85M hits); else if r1 > s, x' = (1−t)x + t·e_i with e_i a pure best response to y, t = 1 − s/r1, y kept
  ("row-mix", ~282k); symmetric "col-mix" with t = 1 − s/r2 (~283k). Observed: every pure best response worked,
  not just some. Other values of t were not tested as constructions (only via the exact one-sided test).
- Row 24 (falsify/024): on the family R=[[0,0],[r1,1]], C=[[1−r2,1],[0,1]], x=y=e1, r1 > s ≥ r2, "a one-sided s-NE
  exists ⇔ (r1,r2) ∈ K_s" held at all 2,002 grid points (286 inside). Mirror region not run.
- Rows 14, 17: the same candidates FAIL in the triangle-minus-kite (1,897/679,402) and with payoffs in [0,2]
  (998/605,507); so for the constructive content the kite inequalities and the payoff bound ≤ 1 were observed to
  be load-bearing. Row 21: candidates still succeeded for s ∈ [1/2, 1) (892,459 hits).
- Verdict item 6: `InKite (1/4) (1/3) 0` holds, so x' = x, y' = y is not always a valid witness.
- Verdict items 3–4 (proved in a deleted scratch file, NOT in the project): `f1 R x y ≤ s ↔ ∀ i, mulVecAt R y i -
  bilin x R y ≤ s` (by `simp [f1]`, same for f2); `∃ i, f1 R x y = mulVecAt R y i - bilin x R y`;
  `bilin x A y = ∑ j, vecMulAt x A j * y j`; `¬ IsApproxNash R C s 0 0`.

## Mathlib facts (Mathlib v4.36.0, confirmed by `qed search --check` in briefings/literature.md §3)
- Exist: `Finset.sup'`, `Finset.le_sup'`, `Finset.sup'_le`, `Finset.sup'_le_iff`, `Finset.le_sup'_iff`,
  `Finset.sup'_lt_iff`, `Finset.exists_mem_eq_sup'` (Mathlib.Data.Finset.Lattice.Fold); `Finset.univ_nonempty`;
  `Finset.exists_max_image`; `Finset.centerMass_le_sup` (Mathlib.Analysis.Convex.Combination);
  `Finset.sum_le_sum`, `Finset.sum_nonneg`, `Finset.mul_sum`, `Finset.sum_mul`, `Finset.sum_add_distrib`,
  `Finset.sum_congr`, `Finset.sum_comm`, `Finset.sum_ite_eq`, `Finset.sum_eq_single`; `Pi.single`,
  `Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul`; `div_le_iff₀`, `lt_div_iff₀`; `mul_le_mul_of_nonneg_left`.
- Do NOT exist: `div_le_iff`, `lt_div_iff` (unsubscripted), `mem_stdSimplex_iff`, `Matrix.dotProduct`,
  `Matrix.mulVec_mono`. No Nash/bimatrix/regret material in Mathlib. No ready-made "x in simplex ⇒ weighted
  average ≤ max" lemma for plain functions.

## Engineering conventions in lean/
- lean4 v4.36.0, Mathlib v4.36.0, `autoImplicit = false`, lib and namespace `Research`; no `Matrix`/`stdSimplex` (deprecated) — hand-rolled sums.
- Module system: every file starts with `module`, uses `public import …`; Defs.lean body is under
  `@[expose] public section`, Main.lean under `public section`. Root lean/Research.lean lists
  `public import Research.Defs`, `public import Research.Main` (a new file must be added there to be built).
- Defs.lean imports: `Mathlib.Basic.Real.Basic` (R0 notes `Mathlib.Data.Real.Basic` as deprecated here),
  `Mathlib.Data.Fintype.Basic`, `Mathlib.Data.Finset.Lattice.Fold`, `Mathlib.Algebra.BigOperators.Group.Finset.Basic`.
- Definitions available (Research.Defs): `IsPayoffMatrix`, `IsMixed`, `mulVecAt`, `vecMulAt`, `bilin`, `f1`, `f2`
  (noncomputable, `Finset.univ.sup' Finset.univ_nonempty …`), `IsApproxNash` (bundles `IsMixed x ∧ IsMixed y`),
  `InKite s r1 r2` (4 non-strict conjuncts). No `DecidableEq` on ι, κ in the statements; index types are `Type*`.
- Standing instructions: confirm every Mathlib name with `qed search --check`; run `qed falsify` on any new
  intermediate claim. Only `qed ledger add` writes the ledger; `qed audit` currently fails only on the 3 `sorry`s.

## Paths worth opening
- lean/Research/Defs.lean, lean/Research/Main.lean, lean/qed-lock.json
- attempts/R0-falsify.md (table rows 12–24), falsify/kitelib.py (`construction`, `one_sided`), falsify/a_kite_tightness.py
- verdicts/R0-formalize.md (items 3–7, disclosure 1 and 6), briefings/literature.md §3
