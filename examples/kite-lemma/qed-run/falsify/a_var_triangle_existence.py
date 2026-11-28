from fractions import Fraction as F
from itertools import product
from qed_falsify import report
from kitelib import *

from a_driver import *
# VARIANT of (a): triangle r1 + r2 <= 2s, restricted to profiles OUTSIDE the kite.
# Level: does the game have ANY s-NE at all (the claim as literally stated)?
n, hit, bad, st = drive(game_cases(3, 20000, 12, 12), region_triangle, S_VALUES, "existence", only_outside_kite=True)
show(n, hit, st)
report(checked=hit, skipped=n - hit, counterexamples=bad, exhausted=False)
