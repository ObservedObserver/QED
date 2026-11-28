from fractions import Fraction as F
from itertools import product
from qed_falsify import report
from kitelib import *

from a_driver import *
# VARIANT of (a): s in [1/2, 1) instead of (0, 1/2).  Level: natural constructions.
n, hit, bad, st = drive(game_cases(8, 30000, 12, 12), region_kite, [F(1, 2), F(3, 5), F(3, 4), F(9, 10), F(99, 100)], "construction")
show(n, hit, st)
report(checked=hit, skipped=n - hit, counterexamples=bad, exhausted=False)
