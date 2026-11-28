from fractions import Fraction as F
from qed_falsify import report
from kitelib import *

# (b) as stated: r in (0,1/2), X,Y in [0,1]; hyp => X+Y < 2 - r/(1-r).  Includes near-tight off-grid points.
rs = sorted({F(k, d) for d in (7, 20, 24, 100) for k in range(1, d) if F(k, d) < F(1, 2)})
grid = grid01((30, 32, 7))
n, h, bad = run_b(rs, grid, lambda r: 2 - r / (1 - r))
# near-tight: points just inside / on the boundary line X+Y = bound
for r in rs:
    B = 2 - r / (1 - r)
    for d in (10**3, 10**6, 10**12):
        for X in (F(1), B - 1, B / 2, B - 1 + F(1, d), 1 - F(1, d)):
            for Y in (B - X, B - X - F(1, d), B - X + F(1, d)):
                if 0 <= X <= 1 and 0 <= Y <= 1:
                    n += 1
                    if hyp_b(r, X, Y):
                        h += 1
                        if not X + Y < B:
                            bad.append({"r": str(r), "X": str(X), "Y": str(Y)})
print(f"r values: {len(rs)}; cases with hypothesis true: {h}")
report(checked=n, counterexamples=bad[:5])
