"""Audit of the prefix witnesses. Python 3.10+ and the standard library only."""
from itertools import combinations, product
from math import e, exp, log
from collections import Counter


def branch(triples, x, bit, stats):
    """bit = None deletes all pivot clauses, 0 and 1 set the pivot."""
    live = {abs(v) for row in triples for v in row}
    live.remove(x)
    rows, binaries = [], []
    for row in triples:
        if x not in row and -x not in row:
            rows.append(row)
        elif bit is not None and (x if bit else -x) not in row:
            pair = tuple(v for v in row if abs(v) != x)
            rows.append(pair)
            binaries.append(pair)
    marked, supply = set(), {x, -x}
    while True:
        signs = set().union(*rows)
        free = sorted(v for v in live if v not in signs or -v not in signs)
        if not free:
            break
        v = free[0]
        live.remove(v)
        m = -v if v in signs else v
        marked.add(m)
        supply.add(-m)
        assert not marked & supply
        for row in triples:
            if marked.intersection(row):
                assert supply.intersection(row)
        for pair in binaries:
            if v in pair or -v in pair:
                if all(abs(w) in live or abs(w) == v for w in pair):
                    assert -m in pair and m not in pair
                    stats["collisions"] += 1
        stats["prefixes"] += 1
        rows = [row for row in rows if v not in row and -v not in row]
    stats["branches"] += 1
    return live


def exercise(rows, stats):
    signs = set().union(*rows)
    if not all(-v in signs for v in signs):
        return
    stats["cores"] += 1
    for v in sorted(s for s in signs if s > 0):
        base = branch(rows, v, None, stats)
        for bit in (0, 1):
            alive = branch(rows, v, bit, stats)
            assert base <= alive
            stats["larger"] += bool(alive - base)


def bounds():
    assert .02*log(100*e) - 7.5*.02*.98**2 < 0
    assert .02*log(50*e) + log(.30*e) < 0
    assert 5.9/(1-exp(-5.9)) < 6
    assert 8/(1-exp(-8)) > 7.5/.98
    assert 5.9/(exp(5.9)-1)*exp(.08) < 1/50
    assert exp(8*(exp(.1)-1))/(1-exp(-5.9)) < e
    assert 2 + 4*log(2*e/25) < 0
    assert e/6**(4/3) < .25


if __name__ == "__main__":
    bounds()
    counts = Counter()
    complete = tuple(combinations(range(1, 5), 3))
    # Repeated pairs test the peeling argument alone, without subsumption.
    for pattern in product((-1, 1), repeat=12):
        s = iter(pattern)
        exercise([tuple(v*next(s) for v in row) for row in complete], counts)
    # A linear triple system with both signs of each variable.
    pasch = [(1, 2, 3), (-1, 4, 5), (-2, -4, 6), (-3, -5, -6)]
    for pattern in product((-1, 1), repeat=6):
        exercise([tuple(v*pattern[abs(v)-1] for v in row) for row in pasch], counts)
    assert counts["cores"] == 6**4 + 2**6
    assert counts["collisions"] and counts["larger"]
    print(dict(sorted(counts.items())))
