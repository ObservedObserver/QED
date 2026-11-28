from fractions import Fraction as F
from qed_falsify import report
from kitelib import *

# VARIANT of (c): sharpness for r in [1/2, 1).  Claim tested: grid sup of X+Y under hyp >= bound - 2/D.
bad, n = [], 0
D = 120
for r in [F(k, 20) for k in range(10, 20)]:
    B = 2 - r / (1 - r)
    best = max((F(i + j, D) for i in range(D + 1) for j in range(D + 1) if hyp_b(r, F(i, D), F(j, D))), default=None)
    n += 1
    if best is None or not (B - F(2, D) <= best):
        bad.append({"r": str(r), "grid_sup_of_X+Y": str(best), "bound": str(B)})
report(checked=n, counterexamples=bad[:5])
