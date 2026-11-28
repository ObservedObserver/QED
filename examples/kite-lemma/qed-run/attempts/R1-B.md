# Attempt R1-B — explicit-witness route to `Research.kite_mixing`

Status: `Research.kite_mixing` is proved in Lean (body replaced in `lean/Research/Main.lean`), via
`Research.kite_mixing_explicit` in the new file `lean/Research/Kite.lean`. `qed audit --json`: **ACCEPTED**
(details in §5). Ledger admissions: see §6.

## 1. Claims worked on

Notation: r1 = f1(x, y), r2 = f2(x, y); S1 = max_i (R y)_i; S2 = max_j (xᵀC)_j;
mix(a; p, q) = a·p + (1 − a)·q (weight a on p). "x̂ is a best response to y" means x̂ ∈ Δ_m and
(R y)_i ≤ x̂ᵀ R y for every i (pure or mixed, any maximiser).

- **C0 (scalar).** 0 < s < r1 and (1 − s) r1 + s r2 ≤ s ⇒ (s/r1)·r2 + (1 − s/r1) ≤ s.
- **C1 (row mixing).** R any real matrix, C with entries in [0, 1], s > 0, x ∈ Δ_m, y ∈ Δ_n, x̂ any mixed best
  response to y, r1 > s, (1 − s) r1 + s r2 ≤ s. Then (mix(s/r1; x, x̂), y) is an s-approximate NE.
- **C2 (column mixing).** Mirror image: C any real matrix, R with entries in [0, 1], s > 0, ŷ any mixed best
  response to x, r2 > s, s r1 + (1 − s) r2 ≤ s. Then (x, mix(s/r2; y, ŷ)) is an s-approximate NE.
- **C3 (explicit witness).** R, C with entries in [0, 1], s > 0, x, y mixed, (r1, r2) ∈ K_s. Define
  W(x, y) = (x, y) if r1 ≤ s and r2 ≤ s; else (mix(s/r1; x, e_i), y) if r1 > s, i a fixed pure best row against y;
  else (x, mix(s/r2; y, e_j)), j a fixed pure best column against x. Then W(x, y) is an s-approximate NE.
- **C4 = locked (a).** Follows from C3 by forgetting the witness.

## 2. Natural-language argument (every step, with the hypotheses used)

**Linearity facts (no hypotheses).** For a real a and vectors p, q:
(L1) mix(a; p, q)ᵀ A y = a·pᵀAy + (1 − a)·qᵀAy; (L2) (mix(a; p, q)ᵀ A)_j = a (pᵀA)_j + (1 − a)(qᵀA)_j; and the
same in the second argument. Each is distributing a finite sum.
(L3) If 0 ≤ a ≤ 1 and p, q are probability vectors then mix(a; p, q) is one: entries a p_i + (1 − a) q_i ≥ 0, sum
a·1 + (1 − a)·1 = 1.

**Bounds from the payoff range.** Let A have entries in [0, 1], p ∈ Δ_m, q ∈ Δ_n.
(B1) (pᵀA)_j = Σ_i p_i A_ij ≤ Σ_i p_i = 1 (uses A_ij ≤ 1, p_i ≥ 0, Σ p = 1). Likewise (A q)_i ≤ 1.
(B2) pᵀ A q ≥ 0 (uses A_ij ≥ 0, p_i ≥ 0, q_j ≥ 0).

**C0.** r1 > s > 0, so r1 > 0 and (s/r1) r2 + 1 − s/r1 = (s r2 + r1 − s)/r1. This is ≤ s iff s r2 + r1 − s ≤ s r1
(multiply by r1 > 0), i.e. iff (1 − s) r1 + s r2 ≤ s, which is the hypothesis. Uses: 0 < s, s < r1, the one kite
inequality. (It is an equivalence, so this kite inequality is exactly what the bound below needs.)

**C1.** Put a = s/r1. From 0 < s < r1: 0 < a < 1 and a·r1 = s. Let x′ = mix(a; x, x̂).
1. x′ ∈ Δ_m by (L3) (uses x, x̂ mixed, 0 ≤ a ≤ 1); y ∈ Δ_n by hypothesis.
2. Row regret. S1 ≤ x̂ᵀRy because every (R y)_i ≤ x̂ᵀRy (best-response hypothesis). By (L1),
   f1(x′, y) = S1 − a xᵀRy − (1 − a) x̂ᵀRy = a (S1 − xᵀRy) + (1 − a)(S1 − x̂ᵀRy) ≤ a·r1 + 0 = s,
   using 1 − a ≥ 0. No bound on the entries of R is used.
3. Column regret. Fix a column j. By (L2), (L1):
   (x′ᵀC)_j − x′ᵀCy = a[(xᵀC)_j − xᵀCy] + (1 − a)[(x̂ᵀC)_j − x̂ᵀCy].
   First bracket ≤ S2 − xᵀCy = r2 (definition of the max; a ≥ 0). Second bracket ≤ 1 − 0 = 1 by (B1) for
   (x̂, C) and (B2) for (x̂, C, y) (uses C ∈ [0,1], x̂ and y mixed; 1 − a ≥ 0). Hence
   (x′ᵀC)_j − x′ᵀCy ≤ a r2 + (1 − a) ≤ s by C0. Taking the max over j: f2(x′, y) ≤ s.
Hypotheses used: 0 < s; C ∈ [0, 1]; x̂ mixed and a best response; x mixed (only for step 1); y mixed (step 1 and
(B2)); r1 > s; (1 − s) r1 + s r2 ≤ s. NOT used: any bound on R, s < 1/2, r1 ≥ 0, r2 ≥ 0, the other kite
inequality.

**C2.** The same argument with the roles of the players exchanged (a = s/r2, y′ = mix(a; y, ŷ)):
f2(x, y′) = a(S2 − xᵀCy) + (1 − a)(S2 − xᵀCŷ) ≤ a r2 = s; and for each row i,
(R y′)_i − xᵀRy′ = a[(Ry)_i − xᵀRy] + (1 − a)[(Rŷ)_i − xᵀRŷ] ≤ a r1 + (1 − a) ≤ s by C0 applied to (r2, r1)
with the inequality (1 − s) r2 + s r1 ≤ s. Uses R ∈ [0, 1]; no bound on C.

**C3.** Pure strategies: e_i is a probability vector and e_iᵀ A y = (A y)_i, xᵀ A e_j = (xᵀA)_j. A maximiser i of
the finite nonempty family (R y)_i exists (m ≥ 1), and then e_i is a best response in the sense above; same for
columns (n ≥ 1). Three cases:
- r1 ≤ s and r2 ≤ s: (x, y) is an s-NE by definition (uses x, y mixed).
- else, r1 > s: apply C1 with x̂ = e_i (uses C ∈ [0,1] and the 3rd conjunct of InKite).
- else: r1 ≤ s and not (r1 ≤ s ∧ r2 ≤ s), so r2 > s; apply C2 with ŷ = e_j (uses R ∈ [0,1] and the 4th conjunct).
The case split is exhaustive by trichotomy on the reals alone; it does not need the fact (true, but unused) that
r1 > s and r2 > s cannot both hold in K_s.

**C4.** ∃ x′ y′ := the two components of W(x, y).

### Hypotheses of the locked statement that are unused
- `hs : s < 1/2` — not used anywhere (Lean's linter also flags it: "Variable name `hs` is not explicitly
  referenced"). `kite_mixing_explicit` is stated without it, for all s > 0.
- The first two conjuncts of `InKite` (0 ≤ r1, 0 ≤ r2) — discarded in the Lean proof (`obtain ⟨-, -, hK3, hK4⟩`).
- Used: `hs0` (0 < s; needed for a = s/r > 0 with r > s), `hR` (column-mix case only), `hC` (row-mix case only),
  `hx`, `hy`, the 3rd kite inequality (row case only), the 4th (column case only), and `Nonempty ι`/`Nonempty κ`
  (existence of pure best responses and the `sup'` in f1, f2).
- Caveat already recorded in verdicts/R0-formalize.md: the locked statement is pure existence; the constructive
  content is carried by `kite_mixing_explicit`, `kite_row_mix`, `kite_col_mix`, not by `kite_mixing` itself.

## 3. Lean declarations produced (`lean/Research/Kite.lean`, namespace `Research`, no `sorry`)

Definitions: `mixv a p q := fun i => a * p i + (1 - a) * q i`; `pureStrat i` (classical `if a = i then 1 else 0`,
no `DecidableEq` argument); `bestRow R y`, `bestCol C x` (`Classical.choose` of a maximiser);
`kiteWitness R C s x y : (ι → ℝ) × (κ → ℝ)` (the three-case profile W above).

Theorems: `isMixed_mixv`, `isMixed_pureStrat`, `vecMulAt_mixv`, `mulVecAt_mixv`, `bilin_mixv_left`,
`bilin_mixv_right`, `bilin_eq_sum_mulVecAt`, `bilin_eq_sum_vecMulAt`, `bilin_pureStrat_left`,
`bilin_pureStrat_right`, `vecMulAt_le_one`, `mulVecAt_le_one`, `bilin_nonneg`, `kite_scalar` (C0),
`kite_row_mix` (C1), `kite_col_mix` (C2), `exists_bestRow`, `exists_bestCol`, `bestRow_spec`, `bestCol_spec`,
`kite_mixing_explicit` (C3):

```lean
theorem kite_mixing_explicit [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (R C : ι → κ → ℝ) (hR : IsPayoffMatrix R) (hC : IsPayoffMatrix C) (s : ℝ) (hs0 : 0 < s)
    (x : ι → ℝ) (y : κ → ℝ) (hx : IsMixed x) (hy : IsMixed y) (hK : InKite s (f1 R x y) (f2 C x y)) :
    IsApproxNash R C s (kiteWitness R C s x y).1 (kiteWitness R C s x y).2
```

`Main.lean` changes (re-read immediately before editing; the other prover had already added
`public import Research.WelfareCap` and term-mode bodies for `welfare_cap*`, which I left untouched):
one added line `public import Research.Kite`, and the body of `kite_mixing` `:= by sorry` replaced by
`:= ⟨_, _, kite_mixing_explicit R C hR hC s hs0 x y hx hy hK⟩`. Statement text untouched (audit
`statement_integrity`: pass, fingerprint equals the locked one). `Research.lean` (root), `Defs.lean`, the lock
file and the ledger file were not edited by hand.

`kiteWitness` uses classical choice for the tie-break among best responses and classical decidability of `≤` on
ℝ, so it is a named, fully specified profile but not a computable function; `kite_row_mix`/`kite_col_mix` are the
choice-free statements (they hold for every best response, pure or mixed).

## 4. `qed falsify` runs (before proving)

| label | script | verdict line |
|---|---|---|
| R1-B row/col mix with any mixed best response, R unbounded, any s>0 | falsify/r1b_rowmix_general.py | `falsify: NO_COUNTEREXAMPLE  (56.49s, 576160 cases checked)` — 120000 games ≤ 4×4, exact Fractions; unbounded matrix entries in [−2, 3]; s chosen in [r1/(1+r1−r2), r1) incl. the kite boundary; both a random mixed best response and a pure one; also checked f1(x′, y) = s exactly |
| R1-B explicit three-case witness, any s>0 | falsify/r1b_witness.py | `falsify: NO_COUNTEREXAMPLE  (72.24s, 560917 cases checked)` — 730611 triples, 560917 in kite; cases self 452262 / row 54499 / col 54156; s ∈ {1/20, 1/5, 1/3, 49/100, 1/2, 3/4, 1, 3/2} ∪ boundary values |

Evidence only (random games up to 4×4); the proof is the Lean one.

## 5. `qed audit --json` (run after `kite_mixing` was proved)

`"ok": true, "verdict": "ACCEPTED"`, 126.9 s, timestamp 2026-11-28T04:01:13-0800. Checks: `source_scan` pass
(5 files, no forbidden constructs); `build` pass (clean `lake build` of 5 modules); `kernel_sorry` pass (no audited
declaration depends on sorryAx); `axioms` pass (only propext, Classical.choice, Quot.sound; all three targets list
exactly these three); `statement_integrity` pass (all three targets match their locked fingerprints);
`kernel_replay` pass (leanchecker replayed 4 modules). At that moment the other prover's `welfare_cap` and
`welfare_cap_sharp` bodies were already in place, so all three locked targets passed; I did not write or check
those two proofs. Diagnostics: 4 warnings of category `other` (unused variables `hs` in `kite_mixing`; `hr0`,
`hX0`, `hY0` in `welfare_cap`), no errors.

Error categories hit on the way (all in a scratch copy outside `lean/`, checked with `lake env lean`; the project
itself never failed to build because of my files):
- `unknown_identifier`: "Unknown constant `Finset.mul_sum`" — the name exists (`qed search --check`: import
  `Mathlib.Algebra.BigOperators.Ring.Finset`) but was not reachable from my narrow imports
  (`Mathlib.Tactic.Linarith/Ring/FieldSimp`). Resolved by `public import Mathlib.Tactic`.
- `tactic_failed` (unsolved goals): `simp [pureStrat]` left `(∑ a, if a = i then … else 0) = …` because the
  classical decidability instance blocks `Finset.sum_ite_eq'`. Resolved with `Finset.sum_eq_single`.
- `tactic_failed`: `field_simp` alone left `s * r2 + (r1 - s) = s * r2 + r1 - s` in `kite_scalar`. Resolved by
  `field_simp; ring`.
- Mathlib names confirmed with `qed search --check` (all ✓): `Finset.le_sup'`, `Finset.sup'_le`,
  `Finset.exists_max_image`, `Finset.sum_add_distrib`, `Finset.mul_sum`, `Finset.sum_mul`, `Finset.sum_le_sum`,
  `Finset.sum_nonneg`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.mem_univ`,
  `Finset.univ_nonempty`, `div_le_iff₀`, `div_le_one`, `div_pos`, `div_mul_cancel₀`,
  `mul_le_mul_of_nonneg_left`, `mul_nonneg`. `sub_le_iff_le_add`, `sub_nonneg`,
  `not_lt`, `lt_trans`. (`Finset.sum_ite_eq`, `Finset.sum_ite_eq'`, `mul_le_of_le_one_right` also exist but are
  not used.)

## 6. `qed ledger add` runs

Final state of `verified_ledger.md` (entries from this attempt, all with axioms
`[Classical.choice, Quot.sound, propext]`, import `Research.Kite`):

| lemma | final result line | fingerprint |
|---|---|---|
| `Research.kite_row_mix` | `ledger += Research.kite_row_mix  [Classical.choice, Quot.sound, propext]` | sha256:f8a4a415…939d53 |
| `Research.kite_mixing_explicit` | `ledger += Research.kite_mixing_explicit  […]` (4th invocation) | sha256:d3f137bc…556b8a |
| `Research.kite_col_mix` | `ledger += Research.kite_col_mix  […]` (2nd invocation) | sha256:372cea82…483799 |
| `Research.kite_scalar` | `ledger += Research.kite_scalar  […]` (printed twice; see below) | sha256:fce4adbb…873f01 |

Failures on the way, all infrastructure races with the other prover's concurrent `qed ledger add`/`qed audit`
(each audit does a clean `lake build` of the same `lean/.lake/build`), not problems in the Lean sources —
a plain `lake build` run right after each failure succeeded ("Build completed successfully (6380 jobs)"):
- `kite_mixing_explicit`, first three invocations: `REFUSED: the lemma did not pass the audit` /
  `✗ build  lake build failed: see raw output`, remaining checks "not run because the build failed".
- `kite_col_mix`, 1st invocation: `✗ statement_integrity  could not read the Lean environment`, diagnostic
  category `missing_import`: "object file '…/lean/.lake/build/lib/lean/Research.olean' of module Research does
  not exist" (the olean had just been wiped by a concurrent clean build).
- `kite_scalar`: the 1st invocation printed `ledger += Research.kite_scalar` but the entry was absent from
  `verified_ledger.md` afterwards (lost update: two processes rewrote the file at the same time). Re-running
  once no other `qed` process was alive added it; the other prover's entries were intact after my writes
  (9 entries listed at the end).
- Resolution used: wait until no other `qed ledger|audit` process is running, then run one admission at a time and
  retry on a build-race failure. Process note for the advisor: concurrent `qed ledger add` calls are not safe
  (shared build directory and unlocked ledger file).

Not admitted (not attempted, small helpers): `isMixed_mixv`, `isMixed_pureStrat`, the `*_mixv` linearity lemmas,
`bilin_eq_sum_*`, `bilin_pureStrat_*`, `vecMulAt_le_one`, `mulVecAt_le_one`, `bilin_nonneg`, `exists_best*`,
`best*_spec`. They compile and are covered by the project-wide audit checks (`kernel_sorry`, `axioms` pass) only
as dependencies of the audited theorems.

## 7. What is NOT done

- No sharpness/necessity result for (a) is formalized: that the kite is the exact region for one-sided mixing
  (falsify/024) remains numerical evidence only. Nothing here says the construction fails outside K_s.
- `kiteWitness` is noncomputable (classical choice of the best response, classical case split on reals); no
  executable algorithm or complexity statement is certified. The exact value f1(x′, y) = s in the row case
  (observed in falsify) is not formalized — only `≤ s`.
- The remark "r1 > s and r2 > s cannot both hold in K_s" is not formalized (not needed).
- I did not prove, review or re-audit `welfare_cap` / `welfare_cap_sharp` (other prover); the ACCEPTED audit
  verdict above covers them only as the tool reported it at 04:01:13. I did not re-run `qed audit` after the
  ledger admissions (no source file of mine changed after that audit; the other prover may have edited
  `WelfareCap.lean`/`Main.lean` since).
- No independent (adversarial) verification of the natural-language argument or of the faithfulness of
  `kiteWitness` to the paper's construction has been done; the paper's own proof was not consulted.
- The falsification runs cover only random games up to 4×4.
