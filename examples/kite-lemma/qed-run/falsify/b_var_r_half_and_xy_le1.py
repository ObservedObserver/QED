from fractions import Fraction as F
from itertools import product
from qed_falsify import report
from kitelib import *

# VARIANT of (b): endpoint r = 1/2 and r in (0,1/2] with X,Y only bounded above (X,Y in [-2,1]).
rs = sorted({F(k, d) for d in (7, 20) for k in range(1, d) if F(k, d) <= F(1, 2)})
grid = sorted({F(i, d) for d in (20, 7) for i in range(-2 * d, d + 1)})
n, h, bad = run_b(rs, grid, lambda r: 2 - r / (1 - r))
n2, h2, bad2 = run_b([F(1, 2)], grid01((30, 32, 7, 240)), lambda r: 2 - r / (1 - r))
print(f"cases with hypothesis true: {h + h2}")
report(checked=n + n2, counterexamples=bad + bad2)
