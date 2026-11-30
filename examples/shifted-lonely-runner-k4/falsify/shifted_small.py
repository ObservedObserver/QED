from fractions import Fraction
from itertools import combinations, product
from qed_falsify import report

def feasible(speeds, shifts, radius):
    low = [[(m + radius - s)/v for m in range(v + 1)]
           for v, s in zip(speeds, shifts)]
    return any(
        all(radius <= (t*v+s)%1 <= 1-radius for v,s in zip(speeds,shifts))
        for endpoints in low for t in endpoints
    )

bad = []
checked = 0
for speeds in combinations(range(1, 8), 4):
    for tail in product([Fraction(j, 4) for j in range(4)], repeat=3):
        shifts = (Fraction(0), *tail)
        checked += 1
        if not feasible(speeds, shifts, Fraction(1, 5)):
            bad.append(dict(speeds=speeds, shifts=list(map(str, shifts))))
report(checked=checked,counterexamples=bad)
