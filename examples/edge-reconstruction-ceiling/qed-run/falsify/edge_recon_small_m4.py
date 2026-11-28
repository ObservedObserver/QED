"""Brute force: all simple graphs on n <= 6 labelled vertices.
Claim tested: every graph on n >= 4 vertices with m >= 4 edges is edge-reconstructible
(i.e. same edge-deck => isomorphic).  Canonical form = min bitmask over all
vertex permutations (exact, numpy-vectorised)."""
from itertools import combinations, permutations
from collections import defaultdict
import numpy as np
from qed_falsify import report

bad, checked, stats = [], 0, {}
for n in range(1, 7):
    pairs = list(combinations(range(n), 2))
    idx = {p: i for i, p in enumerate(pairs)}
    E = len(pairs)
    masks = np.arange(1 << E, dtype=np.int64)
    canon = masks.copy()
    for perm in permutations(range(n)):
        out = np.zeros_like(masks)
        for i, (a, b) in enumerate(pairs):
            j = idx[tuple(sorted((perm[a], perm[b])))]
            out |= ((masks >> i) & 1) << j
        np.minimum(canon, out, out=canon)
    canon = canon.tolist()
    reps = sorted(set(canon))
    by_deck = defaultdict(list)
    for g in reps:
        deck = tuple(sorted(canon[g & ~(1 << i)] for i in range(E) if g >> i & 1))
        by_deck[(bin(g).count("1"), deck)].append(g)
    checked += len(reps)
    nbad = 0
    for (m, deck), gs in by_deck.items():
        if len(gs) > 1:
            nbad += len(gs)
            if n >= 4 and m >= 4:
                bad.append({"n": n, "m": m,
                            "graphs": [[pairs[i] for i in range(E) if g >> i & 1] for g in gs]})
    stats[n] = (len(reps), nbad)
print("n: (iso classes, classes that are NOT edge-reconstructible):", stats)
print("max edge count among non-reconstructible graphs, n>=4:", max(b["m"] for b in bad) if bad else None)
report(checked=checked, counterexamples=bad)
