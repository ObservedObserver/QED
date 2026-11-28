"""R1-B: the explicit three-case witness of kite_mixing_explicit (exact Fractions), s > 0 arbitrary (not only < 1/2).
W(x,y) = (x,y) if r1<=s and r2<=s; else if r1 > s: ((s/r1) x + (1-s/r1) e_i, y), i = FIRST pure best row;
else (x, (s/r2) y + (1-s/r2) e_j), j = first pure best column.  Claim: InKite s r1 r2 => W is an s-NE."""
import random
from fractions import Fraction as F
from qed_falsify import report
from kitelib import regrets, Ry, xC, in_kite

rng = random.Random(7)
def rmixed(n, den=12):
    while True:
        w = [rng.randint(0, den) if rng.random() < 0.8 else 0 for _ in range(n)]
        if sum(w) > 0:
            return [F(a, sum(w)) for a in w]
def rmat(m, n, den):
    return [[F(rng.randint(0, den), den) for _ in range(n)] for _ in range(m)]

def witness(R, C, x, y, s):
    r1, r2 = regrets(R, C, x, y)
    if r1 <= s and r2 <= s:
        return "self", x, y
    if r1 > s:
        u = Ry(R, y); i = u.index(max(u))
        return "row", [(s / r1) * a + (1 - s / r1) * int(k == i) for k, a in enumerate(x)], y
    v = xC(x, C); j = v.index(max(v))
    return "col", x, [(s / r2) * b + (1 - s / r2) * int(k == j) for k, b in enumerate(y)]

bad, hits, n, st = [], 0, 0, {"self": 0, "row": 0, "col": 0}
for _ in range(80000):
    m, k = rng.randint(1, 4), rng.randint(1, 4)
    den = rng.choice([1, 2, 3, 12])
    R, C, x, y = rmat(m, k, den), rmat(m, k, den), rmixed(m), rmixed(k)
    r1, r2 = regrets(R, C, x, y)
    cands = {F(1, 20), F(1, 5), F(1, 3), F(49, 100), F(1, 2), F(3, 4), F(1), F(3, 2)}
    for a, b in ((r1, r2), (r2, r1)):       # s on the kite boundary through (r1, r2)
        if a > 0 and 1 + a - b > 0:
            cands.add(a / (1 + a - b))
    for s in cands:
        n += 1
        if not (s > 0 and in_kite(r1, r2, s)):
            continue
        hits += 1
        name, xp, yp = witness(R, C, x, y, s)
        st[name] += 1
        a1, a2 = regrets(R, C, xp, yp)
        if not (min(xp) >= 0 and sum(xp) == 1 and min(yp) >= 0 and sum(yp) == 1 and a1 <= s and a2 <= s) and len(bad) < 5:
            bad.append({"R": [[str(v) for v in r] for r in R], "C": [[str(v) for v in r] for r in C],
                        "x": [str(v) for v in x], "y": [str(v) for v in y], "s": str(s), "case": name,
                        "regrets_after": [str(a1), str(a2)]})
print(f"triples: {n}; in kite: {hits}; cases: {st}")
report(checked=hits, skipped=n - hits, counterexamples=bad, exhausted=False)
