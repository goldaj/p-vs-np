"""Exhaust the local majority rule used at the boundary of the large block.

The general counting proof is in LowerBound.md. This program only checks
finite properties of the decorated seven-bit block. It uses no graph oracle.
"""
from collections import Counter
from itertools import combinations, product

LINES = ((1, 4, 5), (1, 6, 7), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 5, 6))
F = frozenset(frozenset(s*i for i in line) for s in (-1, 1) for line in LINES)
F = F | {frozenset((1, 2, 4))}
V = frozenset(range(1, 8))


def lit(i, bit):
    return i if bit else -i


def chosen(t):
    return frozenset(lit(i, t if i <= 3 else 1-t) for i in V)


def restrict(f, true):
    return frozenset(frozenset(x for x in c if -x not in true)
                     for c in f if not c & true)


def variables(f):
    return frozenset(abs(x) for c in f for x in c)


def models(f, vertices):
    vs = sorted(vertices)
    result = []
    for bits in product((False, True), repeat=len(vs)):
        word = frozenset(lit(i, b) for i, b in zip(vs, bits))
        if all(c & word for c in f):
            result.append(word)
    return result


def opposite(c):
    return frozenset(-x for x in c)


def pairs(f):
    return {frozenset(abs(x) for x in c) for c in f
            if len(c) == 3 and opposite(c) in f}


def all_subsumptions(f):
    yield f
    for c in f:
        if any(d < c for d in f):
            yield from all_subsumptions(f - {c})


def majority(f):
    """Recognize the one-pin triangle and vote only on its three tips."""
    p = pairs(f)
    if len(p) != 3 or len(set().union(*p)) != 6:
        return None
    count = Counter(i for line in p for i in line)
    if sorted(count.values()) != [1, 1, 1, 2, 2, 2]:
        return None
    tips = [i for i in count if count[i] == 1]
    words = models(f, set(count))
    if any(not all(any(s*i in word for word in words) for s in (-1, 1))
           for i in count):
        return None
    result = set()
    for i in tips:
        score = sum(1 if i in word else -1 for word in words)
        assert score != 0
        result.add(lit(i, score > 0))
    return frozenset(result)


def check():
    words = models(F, V)
    assert len(words) == 9
    for t in (0, 1):
        assert chosen(t) in words
        expected = [w for w in words if lit(1, t) in w]
        assert len(expected) == 4 + t
        for w in expected:
            assert {lit(i, t) for i in (1, 2, 3)} <= w
            assert sum(lit(i, t) in w for i in (4, 5, 6, 7)) <= 1
        for i in sorted(V):
            pin = lit(i, t if i <= 3 else 1-t)
            f = restrict(F, {pin})
            extensions = [w for w in words if pin in w]
            split = [sum(lit(1, b) in w for w in extensions) for b in (0, 1)]
            for g in all_subsumptions(f):
                assert variables(g) == V - {i}
                assert min(map(len, g)) == 2
                assert {x for c in g for x in c} == {s*j for j in V-{i} for s in (-1, 1)}
                assert set(models(g, V-{i})) == {w-{pin} for w in extensions}
                got = majority(g)
                if all(split):
                    assert i >= 4
                    assert got == frozenset(lit(j, t) for j in (1, 2, 3))
                    assert split[t] > split[1-t]
                    assert len(pairs(g)) == 3
                    # Every second canonical pin now forces the port value.
                    for x in chosen(t)-{pin}:
                        assert all(lit(1, t) in w for w in extensions if x in w)
                else:
                    assert got is None and split[1-t] == 0
            print(f"selected={t} pin={pin:+} extensions={split} "
                  f"case={'majority' if all(split) else 'forced'}")

    # Two pins leave at most five variables. Include all partial words and
    # test whether there is an unexpected surviving majority pattern.
    checked = 0
    for pattern in product((-1, 0, 1), repeat=7):
        fixed = {s*i for i, s in enumerate(pattern, 1) if s}
        if not any(fixed <= w for w in words):
            continue
        f = restrict(F, fixed)
        if len(fixed) >= 2:
            assert len(variables(f)) <= 5 and majority(f) is None
        checked += 1
    print("extendible partial words", checked)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    check()
