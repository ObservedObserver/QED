from fractions import Fraction as F
from itertools import product
from qed_falsify import report
from kitelib import *

from a_driver import *
# VARIANT of (a): triangle r1 + r2 <= 2s.  Level: EXACT test whether ANY s-NE of the form (x',y) or (x,y') exists.
n, hit, bad, st = drive(game_cases(2, 20000, 12, 12), region_triangle, S_VALUES, "one-sided")
show(n, hit, st)
report(checked=hit, skipped=n - hit, counterexamples=bad, exhausted=False)
