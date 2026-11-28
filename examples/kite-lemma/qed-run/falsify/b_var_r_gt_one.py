from fractions import Fraction as F
from qed_falsify import report
from kitelib import *

# VARIANT of (b): r > 1 (r = 1 is ill-defined: division by zero).  Same bound 2 - r/(1-r).
rs = sorted({1 + F(k, d) for d in (1, 7, 20) for k in range(1, 3 * d + 1)})
n, h, bad = run_b(rs, grid01((30, 32, 7)), lambda r: 2 - r / (1 - r))
print(f"r values: {len(rs)} in (1,4]; cases with hypothesis true: {h} (0 means vacuous)")
report(checked=n, counterexamples=bad)
