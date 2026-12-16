"""Audit bit-labelled prefix cubes against an independent forward interpreter."""
from collections import Counter, defaultdict
from itertools import product

OUT0, OUT1 = -1, -2


def programs(size):
    choices = []
    for q in range(size):
        targets = (OUT0, OUT1, *range(q+1, size))
        choices.append(tuple(product(range(3), targets, targets)))
    yield from product(*choices)


def simulate(prog, x):
    q, hist, log = 0, (), []
    for _ in prog:
        log.append((q, hist))
        i, lo, hi = prog[q]
        bit = x[i] if i < len(x) else 0
        hist += ((i, bit),)
        q = hi if bit else lo
        if q < 0:
            log.append((q, hist))
            return q == OUT1, log
    assert not prog
    return False, log


def routes(prog, q=0, hist=()):
    if q >= len(prog):
        return
    yield q, hist
    if q >= 0:
        i, lo, hi = prog[q]
        for bit, dest in enumerate((lo, hi)):
            yield from routes(prog, dest, hist + ((i, bit),))


def cube(n, hist):
    req = set(hist)
    if any((i, 1) in req and (i >= n or (i, 0) in req) for i, _ in req):
        return set()
    fixed = {i: b for i, b in req if i < n}
    points = set(product(*[(fixed[i],) if i in fixed else (0, 1) for i in range(n)]))
    assert len(points) == 1 << (n - len(fixed))
    return points


def audit(prog, n, counts):
    actual, reach = defaultdict(set), defaultdict(set)
    for x in product((0, 1), repeat=n):
        result, log = simulate(prog, x)
        assert not prog or log[-1][0] == (OUT1 if result else OUT0)
        counts['inputs'] += 1
        for q, hist in log:
            actual[q, hist].add(x)
            reach[q].add(x)
    merged = defaultdict(set)
    for q, hist in routes(prog):
        c = cube(n, hist)
        assert c == actual.pop((q, hist), set())
        assert not merged[q].intersection(c)
        if c:
            merged[q].update(c)
        counts['nonempty' if c else 'empty'] += 1
    assert not actual and reach == {q: a for q, a in merged.items() if a}
    return reach


def main():
    c = Counter()
    for size in range(4):
        for prog in programs(size):
            c['programs'] += 1
            for n in range(3):
                audit(prog, n, c)
    print(dict(c))
    both = ((0, 1, 1), (0, OUT0, OUT1))
    assert audit(both, 1, Counter())[1] == {(0,), (1,)}
    assert cube(1, ((0, 1), (0, 0))) == set()
    assert cube(1, ((1, 0),)) == {(0,), (1,)}
    assert cube(1, ((1, 1),)) == set()
    diagonal = ((0, 1, 2), (1, 3, OUT0), (1, OUT0, 3), (0, OUT1, OUT1))
    assert audit(diagonal, 2, Counter())[3] == {(0, 0), (1, 1)}
    print('Coincident targets, repeat conflicts, default reads and noncube reach checked.')


if __name__ == '__main__':
    main()
