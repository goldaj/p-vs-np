"""Search all possible counterexamples after projecting the five entries."""
from itertools import combinations, product
from collections import Counter


def check():
    vertices = frozenset(range(5))
    totals = Counter()
    for v in vertices:
        pairs = tuple(frozenset(p) for p in combinations(vertices - {v}, 2))
        assert len(pairs) == 6 and len(set(pairs)) == 6
        # The seventh symbol represents every entry outside these six pairs.
        # It is attainable, for example by taking the empty set.
        for line in product((*pairs, None), repeat=5):
            missing = set(pairs) - set(line)
            assert missing
            totals[len(missing)] += 1
    assert sum(totals.values()) == 5 * 7**5
    assert min(totals) == 1
    print("projected cases:", sum(totals.values()))
    print("cases by number of missing pairs:", dict(sorted(totals.items())))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    check()
