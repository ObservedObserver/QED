from fractions import Fraction as F
from itertools import product
from collections import Counter
from kitelib import *


def region_kite(r1, r2, s):
    return in_kite(r1, r2, s)


def region_triangle(r1, r2, s):
    return r1 + r2 <= 2 * s


def cases_exhaustive_2x2(vals, D):
    sg = simplex_grid(2, D)
    for e in product(vals, repeat=8):
        R = [list(e[0:2]), list(e[2:4])]
        C = [list(e[4:6]), list(e[6:8])]
        for x in sg:
            for y in sg:
                yield R, C, x, y


def drive(cases, region, s_values, level, maxc=4, only_outside_kite=False):
    """level = 'construction': counterexample iff none of self/row-mix/col-mix gives an s-NE.
       level = 'one-sided'   : counterexample iff EXACTLY no s-NE of the form (x',y) or (x,y') exists.
       level = 'existence'   : counterexample iff no s-NE of the game was found at all
                               (exact NE by support enumeration, else all profiles on the 1/12 grid).
    Returns (checked, in_region, counterexamples, stats)."""
    bad, n, hit = [], 0, 0
    stats = Counter()
    ne_cache = {}
    for R, C, x, y in cases:
        r1, r2 = regrets(R, C, x, y)
        for s in s_values:
            n += 1
            if not region(r1, r2, s):
                continue
            if only_outside_kite and in_kite(r1, r2, s):
                continue
            hit += 1
            ok = True
            if level == "construction":
                name, allbr = construction(R, C, x, y, s)
                stats[name] += 1
                if name and not allbr:
                    stats["some-but-not-every-BR-works"] += 1
                ok = name is not None
            elif level == "one-sided":
                if r1 <= s and r2 <= s:
                    stats["self"] += 1
                else:
                    w = one_sided(R, C, x, y, s)
                    stats[w[0] + "-sided" if w else "none"] += 1
                    ok = w is not None
            elif level == "existence":
                key = (tuple(map(tuple, R)), tuple(map(tuple, C)))
                if key not in ne_cache:
                    ne_cache[key] = exact_ne(R, C)
                if ne_cache[key] is not None:
                    stats["exact-NE (support enumeration)"] += 1
                else:
                    g = grid_sne(R, C, s)
                    stats["grid s-NE" if g else "none"] += 1
                    ok = g is not None
            if not ok and len(bad) < maxc:
                bad.append({"R": fs(R), "C": fs(C), "x": fs(x), "y": fs(y), "s": str(s),
                            "regrets": [str(r1), str(r2)], "level": level})
    return n, hit, bad, stats


def show(n, hit, stats):
    print(f"(game, profile, s) triples examined: {n}; with regret pair in the tested region: {hit}")
    for k, v in sorted(stats.items(), key=lambda kv: -kv[1]):
        print(f"  {k}: {v}")
