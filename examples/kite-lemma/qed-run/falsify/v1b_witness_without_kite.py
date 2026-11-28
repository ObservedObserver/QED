"""Verifier R1-B: is `kiteWitness` an s-NE WITHOUT the kite hypothesis?  (expected: no)
Region tested: s in (0,1/2), regrets in the triangle r1,r2>=0, r1+r2<=2s, but NOT in K_s.
Only profiles whose relevant pure best response is UNIQUE are counted, so the Classical.choose
tie-break in bestRow/bestCol is forced and the counterexample applies to the Lean definition."""
import random
from fractions import Fraction as F
from qed_falsify import report
from kitelib import regrets, Ry, xC, in_kite

def witness(R, C, x, y, s):
    r1, r2 = regrets(R, C, x, y)
    if r1 <= s and r2 <= s:
        return "self", x, y, True
    if r1 > s:
        u = Ry(R, y); i = u.index(max(u))
        return "row", [(s / r1) * a + (1 - s / r1) * int(k == i) for k, a in enumerate(x)], y, u.count(max(u)) == 1
    v = xC(x, C); j = v.index(max(v))
    return "col", x, [(s / r2) * b + (1 - s / r2) * int(k == j) for k, b in enumerate(y)], v.count(max(v)) == 1

rng = random.Random(11)
games = [([[F(0), F(0)], [F(1, 2), F(0)]], [[F(0), F(0)], [F(0), F(1)]], [F(1), F(0)], [F(1), F(0)], F(1, 4))]
for _ in range(40000):
    den = rng.choice([2, 3, 4])
    R = [[F(rng.randint(0, den), den) for _ in range(2)] for _ in range(2)]
    C = [[F(rng.randint(0, den), den) for _ in range(2)] for _ in range(2)]
    a, b = rng.randint(0, 4), rng.randint(0, 4)
    games.append((R, C, [F(a, 4), F(4 - a, 4)], [F(b, 4), F(4 - b, 4)], rng.choice([F(1, 5), F(1, 4), F(1, 3), F(2, 5)])))
bad, n, sk = [], 0, 0
for R, C, x, y, s in games:
    r1, r2 = regrets(R, C, x, y)
    if in_kite(r1, r2, s) or not (r1 + r2 <= 2 * s):
        sk += 1; continue
    name, xp, yp, uniq = witness(R, C, x, y, s)
    if not uniq:
        sk += 1; continue
    n += 1
    a1, a2 = regrets(R, C, xp, yp)
    if not (a1 <= s and a2 <= s) and len(bad) < 3:
        bad.append({"R": [[str(v) for v in r] for r in R], "C": [[str(v) for v in r] for r in C], "x": [str(v) for v in x],
                    "y": [str(v) for v in y], "s": str(s), "regrets_before": [str(r1), str(r2)], "case": name,
                    "regrets_after": [str(a1), str(a2)]})
report(checked=n, skipped=sk, counterexamples=bad, exhausted=False)
