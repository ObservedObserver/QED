from fractions import Fraction as F
from itertools import product
from qed_falsify import report
from kitelib import *

from a_driver import *
# VARIANT of (a): hypothesis dropped entirely (region = everything).  Does every game have an s-NE?
# (Nash's theorem says yes; this run documents that the literal existence claim never needs the kite.)
n, hit, bad, st = drive(game_cases(7, 20000, 12, 12), lambda r1, r2, s: True, [F(1, 20), F(1, 5), F(49, 100)], "existence")
show(n, hit, st)
report(checked=hit, skipped=n - hit, counterexamples=bad, exhausted=False)
