from fractions import Fraction as F
from qed_falsify import report
from kitelib import *

# Hand-built family for the triangle variant of (a).  For each s in (0,1/2):
#   R = [[0,0],[2s,1]], C = [[1,1],[0,1]], profile x = y = e1, regrets (2s, 0): on the triangle r1+r2 = 2s, outside K_s.
# CLAIM TESTED (should be True if the one-sided mixing argument extended to the triangle):
#   some s-NE of the form (x', y) or (x, y') exists.   Checked EXACTLY (vertex enumeration).
# Also recorded: the game nevertheless has an exact NE (e2, e2), so the literal existence claim is NOT refuted.
bad, n, ne_ok = [], 0, 0
for s in sorted({F(k, d) for d in (20, 7, 100, 1000) for k in range(1, d) if F(k, d) < F(1, 2)}):
    R = [[F(0), F(0)], [2 * s, F(1)]]
    C = [[F(1), F(1)], [F(0), F(1)]]
    x = y = [F(1), F(0)]
    assert regrets(R, C, x, y) == (2 * s, 0) and not in_kite(2 * s, F(0), s)
    n += 1
    ne_ok += regrets(R, C, [F(0), F(1)], [F(0), F(1)]) == (0, 0)
    if one_sided(R, C, x, y, s) is None and len(bad) < 3:
        bad.append({"s": str(s), "R": fs(R), "C": fs(C), "x": fs(x), "y": fs(y), "regrets": [str(2 * s), "0"],
                    "what_fails": "no s-NE of the form (x',y) or (x,y')", "game_still_has_exact_NE": "(e2,e2)"})
print(f"values of s: {n}; games in which (e2,e2) is an exact NE: {ne_ok}")
report(checked=n, counterexamples=bad)
