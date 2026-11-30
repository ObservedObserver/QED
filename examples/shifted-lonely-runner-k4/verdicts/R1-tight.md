# Round 1 verifier verdict

**Partial.** The phase-grid bridge, certificate checker, and the three fixed-speed applications pass this source review. The general reduction has two coverage premises. Audit and ledger admission are handled by the orchestrator.

## Scope and objections

1. `lean/qed-lock.json` records `Research.shifted_lonely_runner_four` with fingerprint `sha256:317dc0b1ee310fb82e999f1617d7857f68c9e36eeca390adc9e4f67e7687586f`. Its binders match the problem and `lean/Research/Main.lean`: four positive, distinct natural speeds, arbitrary real shifts, one real time for all runners and integer representatives. The proof body in the inspected `Main.lean` is `sorry`. The formal-target footer in `problem.md` still shows its template placeholders.
2. `shifted_1234`, `shifted_1346`, and `shifted_1347` prove the requested inequality for their stated ordered tuples, with arbitrary real shifts. Each applies the generic checker with positive integral periods and a common scale. The tuples are `(1,2,3,4)`, `(1,3,4,6)`, and `(1,3,4,7)`. Coverage of the other normalized speed tuples needs separate evidence.
3. `shifted_four_of_bounded_and_plane_coverage` requires both the uniform radius-`3/10` bound for positive injective speeds of maximum at most 1000 and the radius-`1/4` plane bound for every eligible transverse integer direction. The speed threshold branches account for the equality case. The three concrete tuple results give only instances within the bounded branch.

## Boundary and cast checks

- In `exists_phase_grid`, floor values lie in `[0,B_i-1]` and ranks in `[0,n]`. This makes the largest allowed numerator `(n+1)B_i-1`. Strict-less ranks preserve ties and induce precisely the weak order of fractional parts. A zero coordinate has floor and rank zero. For an integer right-hand side, the sign of the fractional comparison matters only when the integer floor difference equals that right-hand side. The other two cases follow from fractional differences in `(-1,1)`.
- In `intervals_of_phase_grid`, subtracting the anchor shift gives coordinate zero at the anchor. Taking the floor after division by the positive period gives a representative in `[0,P_i)`, including for negative shifts and exact multiples of the period. For the selected intervals `[A_i,B_i]`, the necessary pairwise inequality is `u_j-u_i ≤ B_j-A_i` for every ordered pair. It is sufficient by taking the maximum lower endpoint `A_i-u_i`, and explicitly allows touching endpoints. Restoring the original shift subtracts the anchor shift from the time and adds the integer period quotient to the winding number. The empty-index branch of the interval witness is vacuous, while the anchor requires a nonempty index type.
- In `GridCover.lean`, splits use the inclusive alternatives `p_j ≤ cut` and `cut+1 ≤ p_j`. At a leaf, lower and upper corners are compared to the same period translate. Hence those endpoint checks apply to every interior lattice point. The root is exactly the box with anchored index zero and all other indices running through `0,...,25a_i-1`. Soundness of routing a point through the tree also holds when the cut lies beyond an endpoint.
- The checker multiplies the period `5a_i` and interval `[a_i,4a_i]` by 5, giving integer-grid period `25a_i` and interval `[5a_i,20a_i]`. The proof then divides the checker time by 5 and divides the resulting real interval time by the common factor `C=5a_i v_i`. The normalized position relative to its selected integer lies in `[1/5,4/5]`. For each integer `m`, either `m≤z_i` or `z_i+1≤m`, so both endpoints meet the original weak lower bound.
- In `Reduction.lean`, normalization gives a positive common divisor, a positive injective normalized tuple, and an integer linear combination of its entries equal to 1. For a normalized speed above 1000 the pigeonhole argument uses exactly `10^3` bins and strictly more sample times. The selected last coordinate yields `0<τ<1`, and its exact equality would force any collinearity coefficient to equal `τ`. The Bézout combination of the integer direction would then equal `τ`, contradicting the strict bounds. Rounding the extra time parameter to an integer keeps the error at most `(1/2)(1/10)`, giving radius `1/4+1/20=3/10`. Dividing time by the common divisor restores the original speeds. The half-shift converts the centered radius `3/10` into distance `1/5`.

## Independent checks

I parsed the Lean certificate data as a prefix tree in Python, using integer arithmetic independent of the generator. For each leaf I checked that the allowable integer period indices, obtained by taking the ceiling from the upper endpoint and the floor from the lower endpoint, contain exactly one index. I checked every split for a nonempty disjoint partition and summed leaf volumes.

| Speeds | Leaves | Grid points | Exact rational shift probes |
| --- | ---: | ---: | ---: |
| `(1,2,3,4)` | 226 | 1,125,000 | 2,796 |
| `(1,3,4,6)` | 55 | 375,000 | 2,796 |
| `(1,3,4,7)` | 108 | 110,250,000 | 2,796 |

For each tuple the probes used all scaled shifts with coordinates drawn from the period multiples `0, 1/1009, 1/2, 1, 1008/1009, -1/1009`, and 1,500 seed-65 random scaled shift vectors with integer numerators in `[-10^8,10^8)` and denominators in `[1,2000)`. The exact rational checks compared both directions of all integer-threshold difference constraints near each difference, routed the grid point through the tree, reconstructed the time from the maximum interval lower endpoint, and tested the resulting circular phases against the closed interval. Every probe passed, and all three tuples exercised both endpoints of the permitted interval. The probes provide independent boundary diagnostics. The Lean lemmas and their audits provide the arbitrary-real guarantee.

Ledger candidates are the three fixed-speed theorems, `exists_phase_grid`, `intervals_of_phase_grid`, `shifted_of_checked_cover`, and `shifted_four_of_bounded_and_plane_coverage` with both premises stated. At inspection, the ledger already displayed `shifted_1234`.
