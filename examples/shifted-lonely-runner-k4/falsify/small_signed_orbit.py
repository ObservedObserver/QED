from math import gcd
from random import Random

from qed_falsify import report


def check(prime, template, scale, signs, speeds):
    if min(speeds) <= 0 or len(set(speeds)) != 4 or gcd(*speeds) != 1:
        return None

    inverse = pow(scale, -1, prime)
    representatives = [sign * t for sign, t in zip(signs, template)]
    numerators = [inverse * v - r for v, r in zip(speeds, representatives)]
    if any(n % prime for n in numerators):
        return False

    winding = [n // prime for n in numerators]
    if any(w * speeds[0] != winding[0] * v for v, w in zip(speeds, winding)):
        return all(10 * abs(prime * w - inverse * v) <= prime
                   for v, w in zip(speeds, winding))

    if winding[0] % speeds[0]:
        return False
    factor = abs(inverse - prime * (winding[0] // speeds[0]))
    return factor > 0 and tuple(factor * v for v in speeds) == tuple(template)


rng = Random(127107)
templates = [
    (1, 2, 3, 4), (1, 3, 4, 6), (1, 3, 4, 7), (2, 3, 5, 7),
    (1, 1, 4, 0), (1, 1, 1, 2),
]
cases = [
    (prime, template, scale, (sign,) * 4, template)
    for prime in (71, 107, 127)
    for template in templates[:4]
    for scale, sign in ((1, 1), (prime - 1, -1))
]
for _ in range(10000):
    prime = rng.choice((71, 107, 127))
    template = rng.choice(templates + [tuple(rng.randrange(8) for _ in range(4))])
    scale = rng.randrange(1, prime)
    signs = tuple(rng.choice((-1, 1)) for _ in range(4))
    speeds = tuple((scale * sign * t) % prime + prime * rng.randrange(9)
                   for t, sign in zip(template, signs))
    cases.append((prime, template, scale, signs, speeds))

checked = 0
bad = []
for case in cases:
    result = check(*case)
    if result is not None:
        checked += 1
        if not result:
            bad.append(case)
report(checked=checked, counterexamples=bad)
