# Paper consistency check (qed-paper step 6)

Scope: `paper/sections/*.tex` against the Lean statements in `paper/audit/audit.json` (the audit
re-run by `qed paper build`) and the sources in `lean/Research/`. Each prose statement carrying a
`\leanref` badge was re-read against the Lean statement, hypothesis by hypothesis. The Lean files,
the lock and the ledger were not edited. Checker = the writer (not an independent verifier).

## Statements with a Lean badge (12)

| Paper | Lean theorem | Result | Notes |
|---|---|---|---|
| Lemma (scalar inequality) | `Research.kite_scalar` | match | 0 < s, s < r1, (1-s) r1 + s r2 <= s => s/r1*r2 + (1 - s/r1) <= s. |
| Lemma (row mixing) | `Research.kite_row_mix` | match | R arbitrary, only C a payoff matrix; s > 0 (no upper bound); x, y, x-hat mixed; best-response hypothesis is `forall i, (R y)_i <= xhat^T R y`; weight s/f1 on x. |
| Lemma (column mixing) | `Research.kite_col_mix` | match | Mirror: C arbitrary, R payoff matrix; hypothesis `s f1 + (1-s) f2 <= s`. |
| Theorem (explicit form) | `Research.kite_mixing_explicit` | match | Only s > 0. W_s is defined with the same case order as `kiteWitness` (both <= s; else f1 > s; else column). Prose says the best responses are fixed selections (`Classical.choose`), and a remark says the definition is noncomputable. |
| Theorem (a) | `Research.kite_mixing` | match | 0 < s < 1/2, both payoff matrices, x, y mixed, InKite with all four conjuncts; conclusion is bare existence of (x', y'), stated as such. |
| Lemma (sum form) | `Research.welfareHyp_sum` | match | r <= 1/2, X <= 1, Y <= 1 only. |
| Lemma (cap, weaker side conditions) | `Research.welfare_cap_of_le_half` | match | r <= 1/2, X <= 1, Y <= 1 only. |
| Theorem (b) | `Research.welfare_cap` | match | 0 < r < 1/2, X, Y in [0,1], strict hypothesis, strict conclusion. |
| Lemma (positivity) | `Research.one_sub_div_pos` | match | |
| Lemma (witness point) | `Research.welfareHyp_witness` | match | r < 1, delta > 0; point (1 - r/(1-r) - delta, 1). |
| Lemma (explicit sharpness witness) | `Research.welfare_cap_sharp_witness` | match | Four conjuncts in the same order; delta = min(eps/2, 1 - r/(1-r)). |
| Theorem (c) | `Research.welfare_cap_sharp` | match | |

## Mismatches found and fixed in the prose

1. Abstract: claim (a) was first written without the range of s. Lean has `0 < s`, `s < 1/2`.
   Fixed: the abstract now says "Let 0 < s < 1/2".
2. Introduction, sketch of (a): first draft said "exactly one player has regret > s", which
   relies on r1 + r2 <= 2s, a fact that is not a Lean theorem. Fixed: reworded and pointed to the
   proposition marked "not formalized".
3. Proposition on the geometry of the kite (not formalized): the last sentence had a misplaced
   side condition; restated as "if 0 <= s <= 1 and 0 <= r1, r2 <= s then (r1, r2) in K_s".
4. Discussion: the text said the generated table gives the test domains; it gives label, script,
   outcome, first counterexample (truncated) and case count. Fixed.
5. Bibliography: author initials not confirmed by `briefings/literature.md` were removed; entries
   carry only what the briefing verified (surnames, arXiv ids, and whether only the abstract was read).

## Statements without a Lean badge

- Marked `\unverified` (3): geometry of the kite (r1 + r2 <= 2s etc.); converse of the scalar
  inequality; corollary sup S_r = 2 - r/(1-r), not attained.
- Remarks/examples, stated in the text as not formalized: Nash's theorem implies the bare existence
  statement (a); unused hypotheses (s < 1/2, nonnegativity conjuncts of the kite; r > 0, X, Y >= 0
  in (b)) - these are read off the Lean sources/`welfare_cap_of_le_half`, not separate theorems;
  the example where the construction fails without (1-s) r1 + s r2 <= s (recomputed by hand);
  the numerical observation of falsify run 024.
- Facts (F1)-(F5) of the preliminaries are prose with the names of the corresponding lemmas of
  `Research/Kite.lean`; they carry no badge and are not counted as verified statements.

## Observations not resolved here

- Ledger exclusion 7 / falsify label 030 describe the dropped inequality as "the third kite
  inequality s*r1 + (1-s)*r2 <= s". The recorded counterexample (r1, r2) = (1/2, 0), s = 1/4
  satisfies that inequality (1/8 <= 1/4) and violates (1-s) r1 + s r2 <= s (3/8 > 1/4), which is
  the third conjunct of `InKite`. The paper states the inequality actually violated and notes the
  label. The ledger was not edited.
- The source paper was not retrieved; no statement could be compared with its Lemma 2.3.
- Generated parts not under the writer's control: in Appendix A several Lean statement lines
  (about 120 characters) run past the right margin/page edge; the experiment table truncates long
  counterexamples and has 2 overfull lines. In the body, the four printed Lean statements were
  set in a smaller font so that they fit.
- Generator bug worked around from the section file: a falsify label beginning with "(" directly
  after `\midrule` makes LaTeX fail (booktabs reads "(b)" as an argument). `40-discussion.tex`
  redefines `\midrule` to be followed by an empty group. A fix belongs in `src/qed/paper.py`.
