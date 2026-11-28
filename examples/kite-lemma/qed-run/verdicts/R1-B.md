# Verdict R1-B: accept

Scope: `attempts/R1-B.md` (claims C0–C4), `lean/Research/Kite.lean`, `lean/Research/Main.lean`
(`kite_mixing` only), against claim (a) of `problem.md` and the locked statement.
`welfare_cap*` (other prover) were not reviewed here beyond what the audit tool reports.
No file under `lean/` was edited. Nothing was repaired.

No objection invalidates a step of the proof of `Research.kite_mixing` or of
`Research.kite_mixing_explicit`. The objections below are about wording / over-claims in the
prose and about what the result does and does not certify.

## Objections (numbered, each tied to a step)

1. **§2, C0, last sentence ("It is an equivalence, so this kite inequality is exactly what the
   bound below needs") and the docstring of `kite_scalar` ("≤ s exactly when …").**
   Over-claim / prose–Lean discrepancy. Lean proves only the implication
   `(1-s) r1 + s r2 ≤ s → s/r1 * r2 + (1 - s/r1) ≤ s`. The converse is true as scalar algebra
   but is not formalized, and in any case it is an equivalence for the *upper bound*
   `a r2 + (1-a)` on the new column regret, not for the new column regret itself; it says nothing
   about necessity of the kite for the construction. (§7 of the attempt does concede that no
   necessity result is formalized; the sentence in C0 and the docstring should not suggest one.)
2. **§2, "Hypotheses of the locked statement that are unused", bullet "Used: … `hR` … `hC`".**
   Correct as a description of *this proof*, but must not be read as "needed": as recorded in
   `verdicts/R0-formalize.md` (disclosure 1), the locked existence statement holds without `hR`,
   `hC`, `hK` at all (Nash). The list is a statement about the proof term, not about the theorem.
   Same remark for "`hs0` needed".
3. **§1 C3 / §3 `kiteWitness` ("explicit witness").** The witness is explicit only up to a
   `Classical.choose` tie-break among pure best responses and a classical `if` on real
   inequalities; it is `noncomputable`. The attempt discloses this (§3 last paragraph, §7); a paper
   must keep that disclosure. The choice-free content is `kite_row_mix` / `kite_col_mix` (any mixed
   best response). Faithfulness of this particular three-case construction to the source paper's
   Lemma 2.3(a) was not checked by the prover (stated in §7) and I could not check it either
   (paper not available in the workspace).
4. **§2, C3, case order.** The row case is taken whenever `r1 > s`, including a hypothetical
   `r1 > s ∧ r2 > s`. The prose says this cannot happen in `K_s` "(true, but unused)". I confirm
   both halves: adding the two kite inequalities gives `r1 + r2 ≤ 2s` for every real `s`, so both
   regrets cannot exceed `s`; and the Lean proof indeed does not need it (the row case only uses
   `hK3`). No gap, but the parenthetical fact is asserted without proof in the attempt.
5. **§4 (falsify table).** Evidence only, random games ≤ 4×4, and both runs test the claim *with*
   the kite hypothesis; neither run probes whether the explicit statement is non-trivial. I ran
   that test myself (see "Non-triviality" below).
6. **§5/§6 process.** The ACCEPTED audit quoted in the attempt (04:01:13) predates the ledger
   admissions and the attempt file itself; the attempt says so. Superseded by my own audit below
   (04:13:43, same sources: `Kite.lean` mtime 03:56:19, `Main.lean` 03:56:39).

None of 1–6 is a mathematical error in C0–C4.

## Step-by-step check of the natural-language argument (all hold)

- **L1/L2 (linearity of `xᵀAy`, `(xᵀA)_j`, `(Ay)_i` in the mixed argument):** finite-sum
  distributivity, valid for every real `a`. Lean: `bilin_mixv_left/right`, `vecMulAt_mixv`,
  `mulVecAt_mixv` — no hypotheses, as claimed.
- **L3 (the witness is a mixed strategy):** needs `0 ≤ a ≤ 1`; here `a = s/r` with `0 < s < r`,
  so `0 < a < 1`. Lean: `isMixed_mixv` with `ha0`, `ha1` derived from `div_pos`, `div_le_one`.
  `e_i` is mixed: `isMixed_pureStrat`. Holds.
- **B1/B2 (bound by 1, nonnegativity):** `(x̂ᵀC)_j ≤ Σ x̂_i = 1` uses `C ≤ 1`, `x̂ ≥ 0`, `Σ x̂ = 1`;
  `x̂ᵀCy ≥ 0` uses `C ≥ 0`, `x̂ ≥ 0`, `y ≥ 0`. Both applied to the *best response* x̂ (not to x),
  which is the right vector. Lean: `vecMulAt_le_one hC hxh`, `bilin_nonneg hC hxh hy`. Holds.
- **C0 (algebra):** `(s/r1) r2 + 1 − s/r1 = (s r2 + r1 − s)/r1`, and with `r1 > 0`,
  `≤ s ⇔ s r2 + r1 − s ≤ s r1 ⇔ (1−s) r1 + s r2 ≤ s`. Correct; uses only `0 < s < r1`.
- **C1 step 2 (row regret):** `S1 − a xᵀRy − (1−a) x̂ᵀRy = a(S1 − xᵀRy) + (1−a)(S1 − x̂ᵀRy)`,
  second term `≤ 0` because `S1 ≤ x̂ᵀRy` (sup of quantities each `≤ x̂ᵀRy`; `Finset.sup'_le`) and
  `1 − a ≥ 0`; first term `= a r1 = s`. No bound on R used. Correct.
- **C1 step 3 (column regret, "convexity in x"):** per column `j`, the expression
  `(x′ᵀC)_j − x′ᵀCy` is affine in x′, so it splits as `a[·]_x + (1−a)[·]_x̂`; first bracket
  `≤ r2` (`Finset.le_sup'`, `a ≥ 0`), second `≤ 1 − 0`; then C0; then max over `j`
  (`Finset.sup'_le`). Correct. The max is taken *after* the per-`j` bound, which is the right order.
- **C2 (symmetric case):** genuinely the mirror image; C0 is applied with `(r2, r1)` and the
  4th kite conjunct rewritten as `(1−s) r2 + s r1 ≤ s` (Lean: `by linarith`). Uses `R ∈ [0,1]`
  via `mulVecAt_le_one hR hyh` and `bilin_nonneg hR hx hyh`. Correct.
- **C3 (case split):** exhaustive (`¬(r1 ≤ s ∧ r2 ≤ s)`, `¬(s < r1)` ⇒ `s < r2`); pure best
  response exists by `Finset.exists_max_image` on a nonempty finite type; `e_iᵀRy = (Ry)_i`
  (`bilin_pureStrat_left`). Correct.

Hypotheses not granted by the statement: none used. Everything used is among `hR`, `hC`, `hs0`,
`hx`, `hy`, conjuncts 3 and 4 of `hK`, and the `Fintype`/`Nonempty` instances.

Edge cases:
- `r1 = s` exactly: falls into "self" if `r2 ≤ s`, else into the column case (`¬ s < r1`); never
  divides by a regret that is not `> s > 0`. `a = s/r` is only formed with `r > s > 0`.
- 1×1 game: `f1 = f2 = 0 ≤ s`, "self" case.
- Several best responses: `kite_row_mix`/`kite_col_mix` hold for every (mixed) best response;
  `kiteWitness` picks one by `Classical.choose`; the proof uses only `bestRow_spec`/`bestCol_spec`.
- `s ≥ 1/2` (and `s ≥ 1`): `kite_scalar` and both mixing lemmas hold for all `s > 0`; nothing
  breaks when `1 − s ≤ 0`.

## Evaluation of the "unused hypotheses" claim

Confirmed:
- `hs : s < 1/2` is unused: the linter warning is reproduced in my audit
  (`Research/Main.lean:22:27`, "Variable name `hs` is not explicitly referenced"), and
  `kite_mixing_explicit` is stated and proved without it.
- Conjuncts 1–2 of `InKite` (`0 ≤ r1`, `0 ≤ r2`) are discarded (`obtain ⟨-, -, hK3, hK4⟩`).
- `hR` is used only in the column case, `hC` only in the row case; 3rd kite inequality only in the
  row case, 4th only in the column case. Checked against the Lean terms.
- Caveat as in objection 2: "used" ≠ "necessary" for the locked existence statement.

## Non-triviality of `kite_mixing_explicit` (my own test)

`qed falsify falsify/v1b_witness_without_kite.py` (new script, exact Fractions; region:
`s < 1/2`, `r1, r2 ≥ 0`, `r1 + r2 ≤ 2s`, NOT in `K_s`; only profiles with a unique relevant pure
best response, so the `Classical.choose` tie-break is forced):
`counterexample_found` (3424 cases checked). First counterexample, verified by hand:

    R = [[0,0],[1/2,0]],  C = [[0,0],[0,1]],  x = e1, y = e1,  s = 1/4
    regrets (1/2, 0): conjuncts 1, 2, 4 of InKite hold, conjunct 3 fails (3/8 > 1/4)
    unique best row = 2, so kiteWitness = ((1/2, 1/2), e1), with regrets (1/4, 1/2); 1/2 > s.

So the conclusion of `kite_mixing_explicit` is false for this instance when the third kite
inequality is dropped: the explicit statement is not provable without the kite hypothesis, unlike
the locked `kite_mixing` (which is true without it, by Nash). This counterexample is exact
arithmetic plus hand check, not a Lean proof.

## Does the Lean code prove the locked statement?

My own `qed audit --json` (2026-11-28T04:13:43-0800): `ok: true`, verdict `ACCEPTED`.
- `source_scan` pass (5 files); `build` pass (clean `lake build`, 5 modules); `kernel_sorry` pass;
  `axioms` pass — `Research.kite_mixing` depends on `[propext, Classical.choice, Quot.sound]` only;
  `statement_integrity` pass; `kernel_replay` pass (leanchecker, 4 modules).
- `Research.kite_mixing` fingerprint in the audit output:
  `sha256:a56cb50095682ffc41138d5c3c292d3cc49a6a31b02bdc1628d74b9e483cf98a` — identical to the
  fingerprint in `problem.md` and in `lean/qed-lock.json`; elaborated statement text identical to
  the locked one.
- File times: `lean/qed-lock.json` mtime/ctime 03:46:10 (= `locked_at`); `lean/Research/Defs.lean`
  mtime/ctime 03:41:13. Neither was modified after 03:46:10.
- `Main.lean`: body of `kite_mixing` is `⟨_, _, kite_mixing_explicit R C hR hC s hs0 x y hx hy hK⟩`;
  no `sorry`, `axiom`, `opaque`, `unsafe`, `native_decide`, or redefinition of a `Defs` name in
  `Kite.lean` (read in full).
- Diagnostics: 4 unused-variable warnings only (`hs`; `hr0`, `hX0`, `hY0` in `welfare_cap`).
- Mathlib names spot-checked with `qed search --check` (all found, signatures as used):
  `Finset.le_sup'`, `Finset.sup'_le`, `Finset.exists_max_image`, `div_le_iff₀`, `div_le_one`,
  `div_mul_cancel₀`, `Finset.sum_eq_single`, `mul_le_mul_of_nonneg_left`.

## Sub-lemmas I consider fully established (Lean-checked, standard axioms only)

- `kite_scalar` (C0, one direction only).
- `kite_row_mix` (C1) and `kite_col_mix` (C2), with exactly the hypotheses stated in the prose
  (no bound on R resp. C, any mixed best response, any `s > 0`).
- `kite_mixing_explicit` (C3), for all `s > 0`.
- `Research.kite_mixing` (C4 = locked (a)).
- Helpers: `isMixed_mixv`, `isMixed_pureStrat`, the four `*_mixv` linearity lemmas,
  `bilin_eq_sum_mulVecAt`, `bilin_eq_sum_vecMulAt`, `bilin_pureStrat_left/right`,
  `vecMulAt_le_one`, `mulVecAt_le_one`, `bilin_nonneg`, `exists_bestRow/Col`, `bestRow/Col_spec`
  (compiled and kernel-replayed as dependencies; not individually ledger-audited).

## Prose vs Lean discrepancies

1. C0 / `kite_scalar` docstring say "exactly when" / "equivalence"; Lean has one implication
   (objection 1).
2. Prose C1 step 2 derives the identity `f1(x′, y) = a·r1 + (1−a)(S1 − x̂ᵀRy)`; Lean closes the
   goal with `nlinarith` from the same ingredients (`hS`, `hm`, `har`) — same argument, the
   identity is not a separate Lean statement. The exact value `f1(x′, y) = s` is not formalized
   (disclosed in §7).
3. Prose: "W(x, y) … i a fixed pure best row"; Lean: `Classical.choose`. Consistent, disclosed.
4. Not established anywhere (prose or Lean): necessity/tightness of the kite, computability,
   agreement of the construction with the source paper's.

Otherwise the prose and the Lean development state the same lemmas with the same hypotheses.
