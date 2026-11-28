"""Shared exact-arithmetic helpers for the kite-lemma falsification scripts (Fractions only)."""
from fractions import Fraction as F
from itertools import combinations, product
import random


# ---------- claims (b)/(c) ----------
def hyp_b(r, X, Y):
    return max((1 - r) * (1 - X) + r * (1 - Y), r * (1 - X) + (1 - r) * (1 - Y)) > r


def run_b(rs, grid, bound, maxc=5):
    """Check: hyp_b(r,X,Y) => X+Y < bound(r) for all r in rs, X,Y in grid."""
    bad, n, hyp_true = [], 0, 0
    for r in rs:
        B = bound(r)
        for X in grid:
            for Y in grid:
                n += 1
                if hyp_b(r, X, Y):
                    hyp_true += 1
                    if not (X + Y < B):
                        if len(bad) < maxc:
                            bad.append({"r": str(r), "X": str(X), "Y": str(Y), "X+Y": str(X + Y), "bound": str(B)})
    return n, hyp_true, bad


def grid01(dens):
    return sorted({F(i, d) for d in dens for i in range(d + 1)})


# ---------- bimatrix games ----------
def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def Ry(R, y):
    return [dot(row, y) for row in R]


def xC(x, C):
    return [sum(x[i] * C[i][j] for i in range(len(x))) for j in range(len(C[0]))]


def regrets(R, C, x, y):
    u = Ry(R, y)
    v = xC(x, C)
    return max(u) - dot(x, u), max(v) - dot(v, y)


def in_kite(r1, r2, s):
    return r1 >= 0 and r2 >= 0 and (1 - s) * r1 + s * r2 <= s and s * r1 + (1 - s) * r2 <= s


def is_sne(R, C, x, y, s):
    a, b = regrets(R, C, x, y)
    return a <= s and b <= s


def mix(x, e, t):
    return [(1 - t) * a + t * b for a, b in zip(x, e)]


def unit(k, n):
    return [F(int(i == k)) for i in range(n)]


def transpose(M):
    return [list(c) for c in zip(*M)]


def construction(R, C, x, y, s):
    """The natural candidates.  Returns (name, all_BR_ok) or (None, _).
    self     : (x, y) itself
    row-mix  : x' = (1-t)x + t e_i, i a pure best response to y, t = 1 - s/r1 (smallest t fixing row regret)
    col-mix  : symmetric
    all_BR_ok says whether EVERY pure best response works (not just some)."""
    r1, r2 = regrets(R, C, x, y)
    if r1 <= s and r2 <= s:
        return "self", True
    m, n = len(R), len(R[0])
    if r1 > s:
        t = 1 - s / r1
        u = Ry(R, y)
        oks = [is_sne(R, C, mix(x, unit(i, m), t), y, s) for i in range(m) if u[i] == max(u)]
        if any(oks):
            return "row-mix", all(oks)
    if r2 > s:
        t = 1 - s / r2
        v = xC(x, C)
        oks = [is_sne(R, C, x, mix(y, unit(j, n), t), s) for j in range(n) if v[j] == max(v)]
        if any(oks):
            return "col-mix", all(oks)
    return None, False


# ---------- exact linear algebra / tiny exact LP feasibility ----------
def solve(A, b):
    """Unique solution of square system A z = b over Q, or None if singular."""
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [v / pv for v in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * bb for a, bb in zip(M[i], M[c])]
    return [M[i][n] for i in range(n)]


def feasible_point(ineqs, d):
    """Exact feasibility of {z in simplex Delta_d : a.z <= c for (a,c) in ineqs}.
    The set is a bounded polytope, so it is nonempty iff it has a vertex; enumerate all candidate vertices
    (sum z = 1 plus d-1 tight constraints among z_i >= 0 and the given inequalities)."""
    cons = [([F(-int(i == k)) for i in range(d)], F(0)) for k in range(d)] + list(ineqs)
    ones = [F(1)] * d
    for S in combinations(range(len(cons)), d - 1):
        z = solve([ones] + [cons[k][0] for k in S], [F(1)] + [cons[k][1] for k in S])
        if z is None:
            continue
        if all(dot(a, z) <= c for a, c in cons):
            return z
    return None


def one_sided(R, C, x, y, s):
    """EXACT: is there x' with (x', y) an s-NE, or y' with (x, y') an s-NE?  Returns witness or None."""
    m, n = len(R), len(R[0])
    u = Ry(R, y)
    Cy = [dot(C[i], y) for i in range(m)]
    # f1(x',y) = max(u) - x'.u <= s ;  f2(x',y) = max_j x'.(C_j - Cy) <= s
    ineqs = [([-ui for ui in u], s - max(u))] + [([C[i][j] - Cy[i] for i in range(m)], s) for j in range(n)]
    z = feasible_point(ineqs, m)
    if z is not None:
        return ("row", z)
    v = xC(x, C)
    xR = [sum(x[i] * R[i][j] for i in range(m)) for j in range(n)]
    ineqs = [([-vj for vj in v], s - max(v))] + [([R[i][j] - xR[j] for j in range(n)], s) for i in range(m)]
    z = feasible_point(ineqs, n)
    if z is not None:
        return ("col", z)
    return None


def exact_ne(R, C):
    """Exact Nash equilibrium by support enumeration (equal-size supports, unique solutions). None if not found
    (can only happen for degenerate games)."""
    m, n = len(R), len(R[0])
    for k in range(1, min(m, n) + 1):
        for I in combinations(range(m), k):
            for J in combinations(range(n), k):
                # y on J, value v: rows in I indifferent
                A = [[R[i][j] for j in J] + [F(-1)] for i in I] + [[F(1)] * k + [F(0)]]
                sol = solve(A, [F(0)] * k + [F(1)])
                if sol is None or any(p < 0 for p in sol[:k]):
                    continue
                y = [F(0)] * n
                for j, p in zip(J, sol[:k]):
                    y[j] = p
                A = [[C[i][j] for i in I] + [F(-1)] for j in J] + [[F(1)] * k + [F(0)]]
                sol = solve(A, [F(0)] * k + [F(1)])
                if sol is None or any(p < 0 for p in sol[:k]):
                    continue
                x = [F(0)] * m
                for i, p in zip(I, sol[:k]):
                    x[i] = p
                if regrets(R, C, x, y) == (0, 0):
                    return x, y
    return None


def grid_sne(R, C, s, D=12):
    """Fallback: search all profiles on the 1/D grid for an s-NE."""
    m, n = len(R), len(R[0])
    for x in simplex_grid(m, D):
        for y in simplex_grid(n, D):
            if is_sne(R, C, x, y, s):
                return x, y
    return None


def simplex_grid(d, D):
    if d == 1:
        return [[F(1)]]
    out = []
    for c in product(range(D + 1), repeat=d - 1):
        if sum(c) <= D:
            out.append([F(k, D) for k in c] + [F(D - sum(c), D)])
    return out


def rand_matrix(rng, m, n, den, hi=1):
    return [[F(rng.randint(0, den * hi), den) for _ in range(n)] for _ in range(m)]


def rand_simplex(rng, d, D):
    cuts = sorted(rng.randint(0, D) for _ in range(d - 1))
    pts = [0] + cuts + [D]
    return [F(pts[i + 1] - pts[i], D) for i in range(d)]


def fs(v):
    if isinstance(v, (list, tuple)):
        return [fs(a) for a in v]
    return str(v)


def game_cases(seed, n_random, pay_den, strat_den, hi=1, shapes=((2, 2), (2, 3), (3, 2), (3, 3), (1, 3), (3, 1))):
    """Yield (R, C, x, y): random games/profiles on rational grids, biased so that profiles often have
    one large and one small regret (pure or near-pure profiles included)."""
    rng = random.Random(seed)
    for _ in range(n_random):
        m, n = rng.choice(shapes)
        R = rand_matrix(rng, m, n, pay_den, hi)
        C = rand_matrix(rng, m, n, pay_den, hi)
        for _ in range(6):
            x = rand_simplex(rng, m, strat_den) if rng.random() < 0.6 else unit(rng.randrange(m), m)
            y = rand_simplex(rng, n, strat_den) if rng.random() < 0.6 else unit(rng.randrange(n), n)
            yield R, C, x, y


S_VALUES = [F(1, 20), F(1, 10), F(1, 5), F(1, 4), F(1, 3), F(2, 5), F(9, 20), F(49, 100)]
