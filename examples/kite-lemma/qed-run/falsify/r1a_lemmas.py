from fractions import Fraction as F
from itertools import product
from qed_falsify import report

# R1-A intermediate lemmas, exact rational arithmetic.
# L1 welfareHyp_sum: r <= 1/2, X <= 1, Y <= 1, hyp  ==>  r < (1-r)*((1-X)+(1-Y))
# L2 welfare_cap_of_le_half: same hypotheses        ==>  X + Y < 2 - r/(1-r)
# L3 welfareHyp_witness: r < 1, d > 0               ==>  hyp(r, 1 - r/(1-r) - d, 1)
# L4 one_sub_div_pos: 0 < r < 1/2                   ==>  0 < 1 - r/(1-r)
def hyp(r, X, Y):
    return r < max((1 - r) * (1 - X) + r * (1 - Y), r * (1 - X) + (1 - r) * (1 - Y))

rs = sorted({F(k, d) for d in (1, 2, 3, 7, 16, 40) for k in range(-3 * d, d // 2 + 1) if F(k, d) <= F(1, 2)})
xs = sorted({F(k, 12) for k in range(-36, 13)} | {1 - F(1, 10**6), 1 - F(1, 10**12), F(-10**6)})
bad, n, hyp_true = [], 0, 0
for r, X, Y in product(rs, xs, xs):
    n += 1
    if hyp(r, X, Y):
        hyp_true += 1
        if not (r < (1 - r) * ((1 - X) + (1 - Y))):
            bad.append({"lemma": "L1", "r": str(r), "X": str(X), "Y": str(Y)})
        if not (X + Y < 2 - r / (1 - r)):
            bad.append({"lemma": "L2", "r": str(r), "X": str(X), "Y": str(Y)})
# boundary points just inside the hypothesis: (1-r)a + r b = r + t
for r in rs:
    for b in [F(0), F(1, 7), F(1), F(5)]:
        for t in [F(1, 10**k) for k in (1, 6, 12)]:
            a = (r + t - r * b) / (1 - r)
            if a < 0:
                continue
            for X, Y in ((1 - a, 1 - b), (1 - b, 1 - a)):
                n += 1
                assert hyp(r, X, Y)
                hyp_true += 1
                if not (X + Y < 2 - r / (1 - r)) or not (r < (1 - r) * ((1 - X) + (1 - Y))):
                    bad.append({"lemma": "L1/L2-boundary", "r": str(r), "X": str(X), "Y": str(Y)})
r3 = sorted({F(k, d) for d in (1, 3, 7, 40, 1000) for k in range(-2 * d, d)})
for r in r3:
    for d in [F(1, 10**k) for k in range(0, 13)] + [F(7), F(1, 3)]:
        n += 1
        if not hyp(r, 1 - r / (1 - r) - d, F(1)):
            bad.append({"lemma": "L3", "r": str(r), "d": str(d)})
    if 0 < r < F(1, 2):
        n += 1
        if not (0 < 1 - r / (1 - r)):
            bad.append({"lemma": "L4", "r": str(r)})
print("hypothesis true in", hyp_true, "of the L1/L2 cases")
report(checked=n, counterexamples=bad[:5])
