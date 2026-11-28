from fractions import Fraction as F
from itertools import product
from qed_falsify import report
from kitelib import *

from a_driver import *
# (a) as stated, random games up to 3x3, payoffs on the 1/12 grid in [0,1], strategies on the 1/12 grid.
n, hit, bad, st = drive(game_cases(20261128, 60000, 12, 12), region_kite, S_VALUES, "construction")
show(n, hit, st)
report(checked=hit, skipped=n - hit, counterexamples=bad, exhausted=False)
