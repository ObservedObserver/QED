from itertools import combinations
from random import Random
from qed_falsify import report

def det(g, i, j):
    a,b = g[i]
    c,d = g[j]
    return a*d-b*c

def search(g):
    ds = [[abs(det(g,i,j)) for j in range(4)] for i in range(4)]
    if any(not ds[i][j] for i,j in combinations(range(4),2)):
        return None
    j,k = max(combinations(range(4),2), key=lambda p: ds[p[0]][p[1]])
    i,l = [r for r in range(4) if r not in (j,k)]
    D = ds[j][k]
    C = ds[i][l]
    return any(0 < A <= B <= D and 2*A*B + max(0,2-C)*D <= (A+B)*D
               for A,B in [sorted((ds[i][j],ds[i][k])), sorted((ds[l][j],ds[l][k]))])

rng = Random(930)
vectors = [(a,b) for a in range(-2,3) for b in range(-2,3) if a or b]
cases = combinations(vectors,4)
bad, checked = [], 0
for g in cases:
    r = search(g)
    if r is not None:
        checked += 1
        if not r:
            bad.append(g)
for _ in range(10000):
    g = tuple((rng.randrange(-500,501), rng.randrange(-500,501)) for _ in range(4))
    r = search(g)
    if r is not None:
        checked += 1
        if not r:
            bad.append(g)
report(checked=checked, counterexamples=bad)
