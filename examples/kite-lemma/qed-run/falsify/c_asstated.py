from fractions import Fraction as F
from qed_falsify import report
from kitelib import *

# (c) as stated: for r in (0,1/2), eps>0 exhibit X,Y in [0,1] with hyp and X+Y > 2 - r/(1-r) - eps.
# Witness family: Y = 1, X = 1 - r/(1-r) - d with d = min(eps/2, (1 - r/(1-r))/2... ) kept inside [0,1].
rs = sorted({F(k, d) for d in (7, 20, 24, 100, 1000) for k in range(1, d) if F(k, d) < F(1, 2)})
bad, n = [], 0
for r in rs:
    B = 2 - r / (1 - r)
    for eps in [F(1, 10**k) for k in range(0, 13)] + [F(3), F(1, 3)]:
        n += 1
        d = min(eps / 2, 1 - r / (1 - r))   # X = 1 - r/(1-r) - d >= 0
        X, Y = 1 - r / (1 - r) - d, F(1)
        ok = 0 <= X <= 1 and hyp_b(r, X, Y) and X + Y > B - eps
        ok2 = hyp_b(r, Y, X) and True   # symmetric witness
        if not (ok and ok2):
            bad.append({"r": str(r), "eps": str(eps), "X": str(X), "Y": str(Y)})
print("witness: Y=1, X = 1 - r/(1-r) - min(eps/2, 1 - r/(1-r))")
report(checked=n, counterexamples=bad[:5])
