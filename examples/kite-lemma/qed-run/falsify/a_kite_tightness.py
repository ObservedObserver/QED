from fractions import Fraction as F
from qed_falsify import report
from kitelib import *

# Is K_s the exact region for one-sided mixing?  Family, for (r1, r2) with r1 > s >= r2 >= 0, r1 <= 1:
#   R = [[0,0],[r1,1]], C = [[1-r2, 1],[0,1]], x = y = e1  ->  regrets (r1, r2).
# CLAIM TESTED: "an s-NE of the form (x',y) or (x,y') exists  <=>  (r1,r2) in K_s"  on this family (exact).
bad, n, inside = [], 0, 0
D = 40
for s in [F(1, 10), F(1, 5), F(1, 4), F(1, 3), F(2, 5), F(9, 20)]:
    for a in range(1, D + 1):
        for b in range(0, D + 1):
            r1, r2 = F(a, D), F(b, D)
            if not (r1 > s >= r2):
                continue
            R = [[F(0), F(0)], [r1, F(1)]]
            C = [[1 - r2, F(1)], [F(0), F(1)]]
            x = y = [F(1), F(0)]
            assert regrets(R, C, x, y) == (r1, r2)
            n += 1
            k = in_kite(r1, r2, s)
            inside += k
            if (one_sided(R, C, x, y, s) is not None) != k and len(bad) < 5:
                bad.append({"s": str(s), "r1": str(r1), "r2": str(r2), "in_kite": k})
print(f"points tested: {n}; of which inside K_s: {inside}")
report(checked=n, counterexamples=bad)
