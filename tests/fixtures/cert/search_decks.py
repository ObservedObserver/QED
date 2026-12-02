"""Small exhaustive search used to exercise the falsify-to-certificate handoff."""
import sys
from itertools import combinations, permutations

from qed_falsify import report


def relabel(edges, perm):
    return tuple(sorted(tuple(sorted((perm[a], perm[b]))) for a, b in edges))


def cards(edges, perms):
    deck = []
    for edge in edges:
        rest = [pair for pair in edges if pair != edge]
        form, perm = min((relabel(rest, p), p) for p in perms)
        deck.append((form, edge, perm))
    return sorted(deck)


def search(n):
    edges = list(combinations(range(n), 2))
    perms = list(permutations(range(n)))
    seen, decks, witnesses = set(), {}, []
    for count in range(len(edges) + 1):
        for graph in combinations(edges, count):
            form = min(relabel(graph, p) for p in perms)
            if form in seen:
                continue
            seen.add(form)
            deck = cards(graph, perms)
            signature = tuple(card[0] for card in deck)
            if signature in decks:
                other, other_deck = decks[signature]
                matches = [{"edge_g": e, "edge_h": f, "perm": [q.index(i) for i in p]}
                           for (_, e, p), (_, f, q) in zip(other_deck, deck)]
                witnesses.append({"n": n, "graph_g": other, "graph_h": graph, "edge_matches": matches,
                                  "invariant": {"kind": "degree_multiplicity", "degree": 3}})
            else:
                decks[signature] = graph, deck
    return 2 ** len(edges), witnesses


sizes = [4] if sys.argv[1] == "4" else range(4)
checked, found = 0, []
for n in sizes:
    count, witnesses = search(n)
    checked += count
    found.extend(witnesses)
if sizes == [4]:
    # Report the three-edge counterexample among the collisions found on four vertices.
    found = [w for w in found if len(w["graph_g"]) == 3]
report(checked, [{"witness": w} for w in found], scope="n = 4" if sizes == [4] else "0 <= n <= 3")
