from fractions import Fraction as F
from itertools import product
from qed_falsify import report
from kitelib import *

from a_driver import *
# (a) as stated, EXHAUSTIVE over 2x2 games with payoffs in {0,1/2,1}, profiles on the 1/6 grid, 8 values of s.
# Counterexample = profile in K_s for which none of the natural constructions yields an s-NE.
n, hit, bad, st = drive(cases_exhaustive_2x2([F(0), F(1, 2), F(1)], 6), region_kite, S_VALUES, "construction")
show(n, hit, st)
report(checked=hit, skipped=n - hit, counterexamples=bad)
