# Briefing R1-A

## Direction
Establish the locked theorems `Research.welfare_cap` (claim (b)) and `Research.welfare_cap_sharp` (claim (c)) in Lean.
Both are currently `sorry` in `lean/Research/Main.lean`. Statements are locked (`lean/qed-lock.json`); do not alter
them or `Research.WelfareHyp`. Claim (a) `kite_mixing` is in the same file but is not this direction.

```lean
def WelfareHyp (r X Y : ℝ) : Prop :=      -- lean/Research/Defs.lean
  r < max ((1 - r) * (1 - X) + r * (1 - Y)) (r * (1 - X) + (1 - r) * (1 - Y))
theorem welfare_cap (r X Y : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (h : WelfareHyp r X Y) : X + Y < 2 - r / (1 - r)
theorem welfare_cap_sharp (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ X Y : ℝ, 0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ Y ∧ Y ≤ 1 ∧ WelfareHyp r X Y ∧ 2 - r / (1 - r) - ε < X + Y
```

## Ledger lemmas available
None. `verified_ledger.md` has no verified lemmas yet (only the exclusions below). Nothing may be cited as proved.

## What earlier work established (R0; evidence only, no proofs exist)
- `verdicts/R0-formalize.md` (accept), items 10-12: statements match problem.md clause by clause. Checked in scratch
  (not in the project): `WelfareHyp (1/5) 1 (7/10)`; `¬ WelfareHyp (1/5) 1 (3/4)`; `¬ WelfareHyp (1/5) (3/4) 1`;
  `¬ WelfareHyp (1/5) 1 1`; bound at r = 1/5 is 7/4. The verifier says a hand proof of (b) exists but did not record it.
- `falsify/001-b-as-stated.json`: (b) survived 280,922 exact rational cases (62 values of r; hypothesis true in
  241,478), including points at distance 1e-3, 1e-6, 1e-12 from the line X + Y = bound.
- `falsify/002-c-as-stated-explicit-witness.json`: the candidate Y = 1, X = 1 − r/(1−r) − min(ε/2, 1 − r/(1−r)) was
  valid in all 7,650 tested (r, ε) pairs (510 values of r; ε = 1e0..1e-12, 3, 1/3). Tested, not proved.
- `falsify/003-c-as-stated-brute-force-grid-sup.json`: grid sup of X + Y (step 1/240) lies in [bound − 2/240, bound)
  for 23 values of r, i.e. the sup is approached and not attained.
- Which hypotheses of (b) are load-bearing (`attempts/R0-falsify.md`, "What this does and does not establish"):
  r < 1/2 side, strictness of the hypothesis, and X, Y ≤ 1 are needed. No sign that X, Y ≥ 0 or r > 0 are needed:
  (b) survived for r ∈ [−3, 0] (`005`), at r = 1/2 and with X, Y ∈ [−2, 1] (`011`). For r > 1 the hypothesis was
  never true (`006`, vacuous); r = 1 divides by zero. For (c), X ≥ 0 of the tested witness is where r < 1/2 enters.

## Claims already excluded (exact counterexamples; do not try to prove these or route through them)
- (b) for r ∈ (1/2, 1): r = 51/100, X = 0, Y = 29/30 (`falsify/004`).
- (b) with the smaller constant 2 − 2r: r = 1/24, X = 14/15, Y = 1 (`falsify/007`).
- (b) with a non-strict hypothesis (max ≥ r): r = 1/24, X = 1, Y = 22/23, X + Y = 45/23 = bound (`falsify/008`).
- (b) with X, Y allowed outside [0, 1]: r = 1/20, X = 0, Y = 2 (also X = −1/20, Y = 2) (`falsify/009`).
- "(c) for r ∈ [1/2, 1)" is not meaningful as sharpness: there the sup exceeds the bound (`falsify/010`).

## Mathlib facts (confirmed with `qed search --check` in `briefings/literature.md` §3 unless marked)
- Exist: `max_lt_iff`, `lt_max_iff`, `le_max_iff`, `max_le_iff` (Mathlib.Order.Defs.LinearOrder);
  `div_le_iff₀`, `lt_div_iff₀` (Mathlib.Algebra.Order.GroupWithZero.Basic); `mul_le_mul_of_nonneg_left`;
  `Max.max` is the `max` used in `WelfareHyp`.
- Do NOT exist in this Mathlib: unsubscripted `div_le_iff`, `lt_div_iff`.
- Not checked by name: other `₀` division lemmas (`div_lt_iff₀`, `le_div_iff₀`, ...) and `min_*` lemmas — run
  `qed search --check` before use.
- Tactics (`linarith`, `nlinarith`, `positivity`, `field_simp`, `gcongr`) cannot be confirmed by `--check`; the files
  `Mathlib/Tactic/{Linarith,FieldSimp,Positivity}.lean` do exist in the pinned Mathlib, but the current imports of
  `Defs.lean` are narrow, so whether these tactics are in scope in `Main.lean` is untested.
- `Mathlib.Data.Real.Basic` is reported deprecated here; `Defs.lean` imports `Mathlib.Basic.Real.Basic` instead.
- Literature: no published statement of (b) or (c) found; the source paper could not be retrieved.

## Engineering conventions in `lean/`
- Toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`, `autoImplicit = false`, library `Research`.
- Module system: every file starts with `module`, uses `public import ...`; `Defs.lean` is under
  `@[expose] public section` (definitions unfold downstream), `Main.lean` under `public section`; both in
  `namespace Research`. `lean/Research.lean` is `module` + `public import Research.Defs` / `Research.Main`;
  a new file must follow the same header and be added there.
- `Main.lean` imports only `Research.Defs`, whose imports are `Mathlib.Basic.Real.Basic`, `Mathlib.Data.Fintype.Basic`,
  `Mathlib.Data.Finset.Lattice.Fold`, `Mathlib.Algebra.BigOperators.Group.Finset.Basic`. Extra imports must be added
  explicitly (as `public import`).
- Baseline: `lake build` succeeds with exactly three `declaration uses sorry` warnings; `qed audit` fails only on those.
- Standing instructions: `qed search --check` every Mathlib name before relying on it; `qed falsify` any new claim,
  strengthened bound or intermediate lemma before proving it.

## Paths worth opening
- `lean/Research/Main.lean`, `lean/Research/Defs.lean` (`WelfareHyp` at the end), `lean/qed-lock.json`
- `verdicts/R0-formalize.md` (items 10-12), `attempts/R0-falsify.md` (table rows 1-11)
- `falsify/b_asstated.py`, `falsify/c_asstated.py`, `falsify/kitelib.py` (reusable exact-arithmetic helpers)
- `briefings/literature.md` §3 "Sums and real inequalities"
