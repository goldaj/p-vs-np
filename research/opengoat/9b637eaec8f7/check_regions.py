"""Test all rank-ordered parent choices on at most eight selected vertices."""
from itertools import product


def audit(n):
    # Relabel selected vertices in nondecreasing order of rank. Every nonroot
    # has a parent earlier in this order. A minimum-rank vertex must be the root.
    masks = range(2, 1 << n, 2)
    checks = maps = 0
    for parents in product(*(range(i) for i in range(1, n))):
        maps += 1
        for inside in masks:
            exits = [i for i, p in enumerate(parents, 1)
                     if (inside >> i) & 1 and not (inside >> p) & 1]
            assert exits
            checks += 1
    print(f"selected={n} parent_maps={maps} regions={checks}")
    return checks


def missing_strictness():
    # If nonroot ranks may stay constant, a two-cycle avoids the root.
    parent = [0, 2, 1]
    rank = [0, 1, 1]
    region = {1, 2}
    assert all(rank[parent[x]] <= rank[x] for x in region)
    assert not any(parent[x] not in region for x in region)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    missing_strictness()
    print("total regions:", sum(audit(n) for n in range(1, 9)))
