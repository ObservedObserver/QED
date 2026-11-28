from fractions import Fraction as F
from qed_falsify import report
from kitelib import *

# VARIANT of (b): smaller constant 2 - 2r in place of 2 - r/(1-r), r in (0,1/2).
rs = sorted({F(k, d) for d in (7, 20, 24) for k in range(1, d) if F(k, d) < F(1, 2)})
n, h, bad = run_b(rs, grid01((30, 32, 7)), lambda r: 2 - 2 * r)
print(f"cases with hypothesis true: {h}")
report(checked=n, counterexamples=bad)
