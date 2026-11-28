from fractions import Fraction as F
from itertools import product
from qed_falsify import report
from kitelib import *

from a_driver import *
# VARIANT of (a): payoffs in [0,2].  Level: does the game have ANY s-NE at all?
n, hit, bad, st = drive(game_cases(6, 30000, 12, 12, hi=2), region_kite, S_VALUES, "existence")
show(n, hit, st)
report(checked=hit, skipped=n - hit, counterexamples=bad, exhausted=False)
