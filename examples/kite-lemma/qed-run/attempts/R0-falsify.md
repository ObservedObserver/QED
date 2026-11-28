# R0 — falsification pass (numerical / exact testing only, no proofs)

Direction: look for counterexamples before anyone invests in a proof.
All arithmetic is exact (`fractions.Fraction`). Scripts are in `falsify/` (shared helpers: `falsify/kitelib.py`,
`falsify/a_driver.py`); every run was made with `qed falsify <script> --label ...` and logged to `falsify/NNN-*.json`.

## Headline findings

1. **(a), (b), (c) as stated: no counterexample found.**
2. **(a) as literally stated cannot be refuted by any variant of its hypothesis.** The conclusion is "the game
   has an s-approximate NE", and every tested game has an exact NE (found by exact support enumeration in all
   1,033,190 region hits of runs 016/019/020, including a run with the hypothesis dropped entirely). This is what
   Nash's theorem predicts. So the kite hypothesis, the payoff bound and s < 1/2 are not load-bearing for the
   literal existence statement; they are load-bearing only for the *constructive* content (an s-NE obtained from
   (x, y) by moving one player). The orchestrator should decide which statement to lock: the literal one is
   true for a reason unrelated to the kite, and a formal proof of it via the kite needs no fixed-point theorem,
   whereas "via Nash" would.
3. **The constructive version is where the hypotheses bite.** In the kite, the following always produced an
   s-NE (0 failures in 3.4M region hits): keep (x, y) if both regrets ≤ s; otherwise, if r1 > s, take
   x' = (1−t)x + t·e_i with e_i ANY pure best response to y and t = 1 − s/r1, keeping y (symmetrically for
   r2 > s). Every pure best response worked, not just some.
4. **(b) is false for r ∈ (1/2, 1)**, false with the constant 2 − 2r, false with a non-strict hypothesis, and
   false if X, Y may exceed 1. It survived at r = 1/2, for r ≤ 0, and with X, Y unbounded below.

## Table

Verdict key: REFUTED = concrete exact counterexample in the log. SURVIVED N = no counterexample in N cases
(evidence, not proof). "Region hits" = (game, profile, s) triples whose regret pair lies in the tested region.

| # | Claim / variant | Test | Verdict | Log |
|---|---|---|---|---|
| 1 | **(b) as stated** | 62 values of r in (0,1/2); X,Y on merged grids (den. 7, 30, 32) plus near-boundary points at distance 1e-3, 1e-6, 1e-12 from the line X+Y = bound | SURVIVED 280,922 (hypothesis true in 241,478) | `001-b-as-stated.json` |
| 2 | **(c) as stated**, explicit witness Y = 1, X = 1 − r/(1−r) − min(ε/2, 1 − r/(1−r)) | 510 values of r, ε = 10^0..10^-12, 3, 1/3 | SURVIVED 7,650 (witness always valid) | `002-c-as-stated-explicit-witness.json` |
| 3 | **(c) as stated**, no witness formula: brute-force sup of X+Y on the 1/240 grid is in [bound − 2/240, bound) | 23 values of r | SURVIVED 23 | `003-c-as-stated-brute-force-grid-sup.json` |
| 4 | (b) variant: r ∈ [1/2, 1) | 63 values of r | **REFUTED**: r = 51/100, X = 0, Y = 29/30; X+Y = 29/30 ≥ 47/49 | `004-b-variant-r-in-1-2-1.json` |
| 5 | (b) variant: r ≤ 0 (r ∈ [−3, 0]) | 79 values of r | SURVIVED 354,631 | `005-b-variant-r-0.json` |
| 6 | (b) variant: r > 1 (r ∈ (1, 4]) | 78 values of r | SURVIVED 350,142, but **vacuously**: the hypothesis was never true. (r = 1 is ill-defined: division by zero.) | `006-b-variant-r-1.json` |
| 7 | (b) variant: constant 2 − 2r | 26 values of r | **REFUTED**: r = 1/24, X = 14/15, Y = 1; X+Y = 29/15 ≥ 23/12 | `007-b-variant-constant-2-2r.json` |
| 8 | (b) variant: hypothesis non-strict (≥ r) | 26 values of r, boundary points added | **REFUTED**: r = 1/24, X = 1, Y = 22/23; X+Y = 45/23 = bound | `008-b-variant-non-strict-hypothesis.json` |
| 9 | (b) variant: X, Y ∈ [−1, 2] | 15 values of r | **REFUTED**: r = 1/20, X = 0, Y = 2 (also X = 1/20, Y = 19/10) | `009-b-variant-x-y-outside-0-1.json` |
| 10 | (c) variant: r ∈ [1/2, 1) | 10 values of r | SURVIVED 10, trivially for r > 1/2: there the grid sup *exceeds* the bound (row 4), so "sharp" is the wrong word | `010-c-variant-r-in-1-2-1.json` |
| 11 | (b) variant: endpoint r = 1/2; and r ∈ (0,1/2] with X, Y ∈ [−2, 1] (only bounded above) | | SURVIVED 150,302 | `011-b-variant-r-1-2-endpoint-x-y-only-bounde.json` |
| 12 | **(a) as stated**, exhaustive: all 6,561 2×2 games with payoffs in {0, 1/2, 1}, all profiles on the 1/6 grid, 8 values of s in [1/20, 49/100] | counterexample = profile in K_s where no natural construction gives an s-NE | SURVIVED 1,588,888 region hits (self 1,329,836; row-mix 129,526; col-mix 129,526) | `012-a-as-stated-exhaustive-2x2-constructions.json` |
| 13 | **(a) as stated**, random: 60,000 games of shapes up to 3×3 (incl. 1×3, 3×1), payoffs and strategies on the 1/12 grid | same | SURVIVED 1,826,410 region hits (self 1,520,341; row-mix 152,196; col-mix 153,873) | `013-a-as-stated-random-up-to-3x3-constructio.json` |
| 14 | (a) variant: triangle r1 + r2 ≤ 2s — construction level | natural constructions | **CONSTRUCTION FAILS** in 1,897 of 679,402 hits, e.g. R = [[1/3,5/6],[3/4,11/12]], C = [[11/12,11/12],[2/3,1/4]], x = e1, y = e2, s = 1/20, regrets (1/12, 0) | `014-a-variant-triangle-construction-level.json` |
| 15 | (a) variant: triangle — one-sided level, exact (vertex enumeration of the polytope of x' with (x', y) an s-NE, and of y') | random games | **ONE-SIDED CLAIM REFUTED** in 343 of 680,831 hits: no s-NE of the form (x', y) or (x, y') at all | `015-a-variant-triangle-one-sided-exact.json` |
| 16 | (a) variant: triangle minus kite — existence level (the claim as literally stated) | exact NE by support enumeration | SURVIVED 72,389 hits; an exact NE was found in every one | `016-a-variant-triangle-existence-level.json` |
| 17 | (a) variant: payoffs in [0, 2] — construction level | | **CONSTRUCTION FAILS** in 998 of 605,507 hits | `017-a-variant-payoffs-in-0-2-construction-le.json` |
| 18 | (a) variant: payoffs in [0, 2] — one-sided level, exact | | **ONE-SIDED CLAIM REFUTED** in 104 of 602,797 hits | `018-a-variant-payoffs-in-0-2-one-sided-exact.json` |
| 19 | (a) variant: payoffs in [0, 2] — existence level | | SURVIVED 600,801 hits; exact NE found in every one | `019-a-variant-payoffs-in-0-2-existence-level.json` |
| 20 | (a) variant: hypothesis dropped — existence level | 20,000 random games, s ∈ {1/20, 1/5, 49/100} | SURVIVED 360,000; exact NE found in every one | `020-a-variant-no-hypothesis-existence-level.json` |
| 21 | (a) variant: s ∈ [1/2, 1) — construction level | s ∈ {1/2, 3/5, 3/4, 9/10, 99/100} | SURVIVED 892,459 hits (constructions still work) | `021-a-variant-s-in-1-2-1-constructions.json` |
| 22 | (a) variant: triangle, hand-built family R = [[0,0],[2s,1]], C = [[1,1],[0,1]], x = y = e1, regrets (2s, 0) | one-sided, exact, 502 values of s in (0,1/2) | **ONE-SIDED CLAIM REFUTED for every s tested**; but (e2, e2) is an exact NE of every one of these games | `022-a-variant-triangle-hand-built-family-one.json` |
| 23 | (a) variant: payoffs in [0, 2], hand-built family R = [[0,0],[s/(1−s),2]], C = [[2,2],[0,2]], x = y = e1, regrets (s/(1−s), 0) ∈ K_s | same | **ONE-SIDED CLAIM REFUTED for every s tested**; (e2, e2) is still an exact NE | `023-a-variant-payoffs-in-0-2-hand-built-fami.json` |
| 24 | Extra: K_s is exactly the region where one-sided mixing works, on the family R = [[0,0],[r1,1]], C = [[1−r2,1],[0,1]], x = y = e1 (r1 > s ≥ r2) | "one-sided s-NE exists ⇔ (r1,r2) ∈ K_s", exact, 6 values of s, (r1,r2) on the 1/40 grid | SURVIVED 2,002 points (286 inside K_s): the equivalence held at every point | `024-a-kite-is-exact-region-for-one-sided-mix.json` |

## What this does and does not establish

Established (exact, concrete):
- (b) fails for r ∈ (1/2, 1), with constant 2 − 2r, with a non-strict hypothesis, and with X, Y allowed above 1.
  So in (b) the hypotheses r ≤ 1/2, strictness, and X, Y ≤ 1 are load-bearing, and the constant is not improvable
  to 2 − 2r. The lower bounds X, Y ≥ 0 and r > 0 showed no sign of being needed for (b) (rows 5, 11); for (c)
  the witness needs X ≥ 0, which is where r < 1/2 enters.
- For the triangle variant and the payoffs-above-1 variant of (a), what is refuted is the **one-sided mixing
  claim** ("an s-NE exists that changes only one player's strategy"), exactly, on explicit games (rows 15, 18,
  22, 23). The natural constructions fail there too (rows 14, 17).
- **Not refuted, and not refutable:** the literal variants "if the regret pair is in the triangle / payoffs may
  exceed 1, then the game has an s-NE". Every counterexample game above has an exact NE (rows 16, 19, 20, 22, 23).
  I established "this construction, and every one-sided modification, fails", not "the claim is false".

Not established:
- Nothing here is a proof of (a), (b) or (c). Grids are finite: r, X, Y, s, payoffs and strategies were rational
  with small denominators; games were at most 3×3. Larger games were not tested.
- The existence-level runs relied on equal-size support enumeration finding an exact NE; it did so in every
  tested game, so the grid-search fallback in `kitelib.grid_sne` was never exercised.
- Row 24 tests tightness of the kite only on one two-parameter family and only for the region r1 > s ≥ r2
  (the mirror region follows by swapping players, which was not run separately).
- "Natural candidates" for (a) means exactly: (x, y) itself; row-mix toward a pure best response with
  t = 1 − s/r1; the symmetric col-mix. Other choices of t were covered only through the exact one-sided test.
