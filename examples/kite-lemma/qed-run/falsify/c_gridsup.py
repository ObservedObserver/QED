from fractions import Fraction as F
from qed_falsify import report
from kitelib import *

# (c) independent check, no witness formula: brute-force sup of X+Y over the 1/D grid subject to hyp;
# claim: sup_grid >= bound - 2/D  (and, by (b), sup_grid < bound).
bad, n = [], 0
D = 240
for r in [F(k, 40) for k in range(1, 20)] + [F(1, 3), F(1, 7), F(49, 100), F(1, 100)]:
    B = 2 - r / (1 - r)
    best = max((F(i + j, D) for i in range(D + 1) for j in range(D + 1) if hyp_b(r, F(i, D), F(j, D))), default=None)
    n += 1
    if best is None or not (B - F(2, D) <= best < B):
        bad.append({"r": str(r), "grid_sup": str(best), "bound": str(B)})
report(checked=n, counterexamples=bad[:5])
