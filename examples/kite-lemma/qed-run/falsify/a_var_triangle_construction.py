from fractions import Fraction as F
from itertools import product
from qed_falsify import report
from kitelib import *

from a_driver import *
# VARIANT of (a): kite replaced by triangle r1 + r2 <= 2s.  Level: do the natural constructions still work?
n, hit, bad, st = drive(game_cases(1, 20000, 12, 12), region_triangle, S_VALUES, "construction")
show(n, hit, st)
report(checked=hit, skipped=n - hit, counterexamples=bad, exhausted=False)
