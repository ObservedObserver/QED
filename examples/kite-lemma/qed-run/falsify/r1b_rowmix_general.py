"""R1-B intermediate claims (exact Fractions).
ROW lemma: R arbitrary real entries (here in [-2,3]), C entries in [0,1], s > 0 (any size), x, y mixed,
xh ANY mixed best response to y (mixture over argmax rows), r1 = f1 > s, (1-s) r1 + s r2 <= s.
Then x' = (s/r1) x + (1 - s/r1) xh is mixed, f1(x',y) == s exactly, f2(x',y) <= s.
COL lemma: mirror image (C arbitrary, R in [0,1], s r1 + (1-s) r2 <= s, r2 > s).
s is chosen adaptively in [r1/(1+r1-r2), r1) so that every sampled game with r1 > 0 is a hit (incl. boundary)."""
import random
from fractions import Fraction as F
from qed_falsify import report
from kitelib import regrets, Ry, transpose

rng = random.Random(20261128)

def rmixed(n, den=12):
    while True:
        w = [rng.randint(0, den) if rng.random() < 0.8 else 0 for _ in range(n)]
        if sum(w) > 0:
            return [F(a, sum(w)) for a in w]

def rmat(m, n, lo, hi, den):
    return [[F(rng.randint(lo * den, hi * den), den) for _ in range(n)] for _ in range(m)]

def check_row(R, C, x, y, bad, tag):
    r1, r2 = regrets(R, C, x, y)
    if r1 <= 0 or 1 + r1 - r2 <= 0:
        return 0
    lo = r1 / (1 + r1 - r2)
    if not lo < r1:
        return 0
    u = Ry(R, y)
    arg = [i for i in range(len(u)) if u[i] == max(u)]
    hits = 0
    for s in (lo, (lo + r1) / 2, (lo + 3 * r1) / 4, lo + (r1 - lo) * F(rng.randint(0, 99), 100)):
        if not (s > 0 and r1 > s and (1 - s) * r1 + s * r2 <= s):
            continue
        w = rmixed(len(arg))
        xh = [F(0)] * len(x)
        for k, i in enumerate(arg):
            xh[i] = w[k]
        for cand in (xh, [F(int(i == arg[0])) for i in range(len(x))]):
            hits += 1
            xp = [(s / r1) * a + (1 - s / r1) * b for a, b in zip(x, cand)]
            a1, a2 = regrets(R, C, xp, y)
            ok = min(xp) >= 0 and sum(xp) == 1 and a1 == s and a2 <= s
            if not ok and len(bad) < 5:
                bad.append({"side": tag, "R": [[str(v) for v in r] for r in R], "C": [[str(v) for v in r] for r in C],
                            "x": [str(v) for v in x], "y": [str(v) for v in y], "s": str(s), "xh": [str(v) for v in cand],
                            "regrets_before": [str(r1), str(r2)], "regrets_after": [str(a1), str(a2)]})
    return hits

bad, hits, n = [], 0, 0
for _ in range(60000):
    m, k = rng.randint(1, 4), rng.randint(1, 4)
    den = rng.choice([1, 2, 3, 12])
    x, y = rmixed(m), rmixed(k)
    n += 2
    # row lemma: R unbounded, C in [0,1]
    hits += check_row(rmat(m, k, -2, 3, den), rmat(m, k, 0, 1, den), x, y, bad, "row")
    # column lemma = row lemma on the transposed, swapped game: C unbounded, R in [0,1]
    R, C = rmat(m, k, 0, 1, den), rmat(m, k, -2, 3, den)
    hits += check_row(transpose(C), transpose(R), y, x, bad, "col")
print(f"games: {n}; (game, s, best response) hits checked: {hits}")
report(checked=hits, skipped=0, counterexamples=bad, exhausted=False)
