from fractions import Fraction as F
from qed_falsify import report
from kitelib import *

# VARIANT of (b): hypothesis weakened to max{...} >= r (non-strict), conclusion still strict.
bad, n = [], 0
rs = sorted({F(k, d) for d in (7, 20, 24) for k in range(1, d) if F(k, d) < F(1, 2)})
for r in rs:
    B = 2 - r / (1 - r)
    for X in grid01((30, 32, 7)) + [B - 1]:
        for Y in grid01((30, 32, 7)) + [B - 1]:
            n += 1
            if max((1 - r) * (1 - X) + r * (1 - Y), r * (1 - X) + (1 - r) * (1 - Y)) >= r and not X + Y < B:
                if len(bad) < 5:
                    bad.append({"r": str(r), "X": str(X), "Y": str(Y), "X+Y": str(X + Y), "bound": str(B)})
report(checked=n, counterexamples=bad)
