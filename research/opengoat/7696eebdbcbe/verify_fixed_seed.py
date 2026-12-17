"""Exhaustive small checks for the fixed-seed vertex-cover equivalence."""
from itertools import combinations

def check(n, triples, seed):
    outside = sorted(set(range(n)) - seed)
    edges = {t - seed for t in triples if len(t & seed) == 1}
    cases = 0
    for m in range(1 << len(outside)):
        added = {v for i, v in enumerate(outside) if (m >> i) & 1}
        w = seed | added
        protects = all(not (t & seed) or len(t & w) >= 2 for t in triples)
        covers = all(edge & added for edge in edges)
        assert protects == covers
        cases += 1
    return cases

if __name__ == "__main__":
    n = 4
    possible = tuple(map(frozenset, combinations(range(n), 3)))
    count = 0
    for mask in range(1 << len(possible)):
        triples = [t for i, t in enumerate(possible) if (mask >> i) & 1]
        for s in range(1 << n):
            seed = {v for v in range(n) if (s >> v) & 1}
            count += check(n, triples, seed)
    assert count == 16 * 3**4
    print(count, "family/seed/superset triples checked")
