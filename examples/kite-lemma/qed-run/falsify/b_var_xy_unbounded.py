from fractions import Fraction as F
from qed_falsify import report
from kitelib import *

# VARIANT of (b): X, Y allowed outside [0,1] (range [-1, 2]), r in (0,1/2).
rs = sorted({F(k, d) for d in (7, 20) for k in range(1, d) if F(k, d) < F(1, 2)})
grid = sorted({F(i, d) for d in (20, 7) for i in range(-d, 2 * d + 1)})
n, h, bad = run_b(rs, grid, lambda r: 2 - r / (1 - r))
print(f"cases with hypothesis true: {h}")
report(checked=n, counterexamples=bad)
