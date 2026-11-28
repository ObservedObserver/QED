from fractions import Fraction as F
from qed_falsify import report
from kitelib import *

# VARIANT of (b): r in [1/2, 1) instead of (0, 1/2).  Same bound 2 - r/(1-r).
rs = sorted({F(k, d) for d in (7, 20, 24, 100) for k in range(1, d) if F(1, 2) <= F(k, d) < 1})
n, h, bad = run_b(rs, grid01((30, 32, 7)), lambda r: 2 - r / (1 - r))
print(f"r values: {len(rs)} in [1/2,1); cases with hypothesis true: {h}")
report(checked=n, counterexamples=bad)
