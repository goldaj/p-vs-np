"""Test private pins, terminal states, models, sign changes and permutations."""
from collections import Counter
from itertools import permutations, product


LINES = ("145", "167", "246", "257", "347", "356")
BASE = frozenset(frozenset(sign*int(x) for x in line)
                 for line in LINES for sign in (-1, 1))
DECORATION = frozenset([1, 2, 4])
BLOCK = BASE | {DECORATION}


def assign(f, literal):
    return frozenset(c - {-literal} for c in f if literal not in c)


def options(f):
    for c in f:
        if len(c) == 1:
            yield "unit", assign(f, next(iter(c)))
        if any(d < c for d in f):
            yield "subsumed", f - {c}
    literals = set().union(*f)
    for x in literals:
        if -x not in literals:
            yield "pure", assign(f, x)


def outcomes(f, history=()):
    successors = list(options(f))
    if not successors:
        yield history, f
    for kind, g in successors:
        yield from outcomes(g, history + (kind,))


def unsigned(c):
    return frozenset(map(abs, c))


def paired(f):
    return {unsigned(c) for c in f if len(c) == 3 and frozenset(-x for x in c) in f}


def recover(f):
    # In the ambient formula, each incident vertex contributes four clauses
    # on the same three-variable support. They have no complementary pair.
    pairs = paired(f)
    active = set().union(*pairs)
    assert len(active) == 6 and all(c & d for c in pairs for d in pairs)
    mult = Counter(unsigned(c) for c in f if len(c) == 3)
    ports = {v for s, count in mult.items() if count == 4 for v in s if v in active}
    assert len(ports) == 2
    return ports


def parity(port, first, second, charge):
    return {frozenset(-v if b else v for b, v in zip(bits, (port, first, second)))
            for bits in product(range(2), repeat=3) if sum(bits) % 2 != charge}


def local_models(f, ids):
    counts = Counter()
    for values in product(range(2), repeat=6):
        bits = dict(zip(ids, values))
        if all(any(bits[abs(x)] == (x > 0) for x in c) for c in f):
            counts[bits[1], bits[2]] += 1
    assert counts and not counts[0, 1] and not counts[1, 0]
    return counts[0, 0], counts[1, 1]


def show(c):
    assert all(x > 0 for x in c) or all(x < 0 for x in c)
    return ("+" if min(c) > 0 else "-") + "".join(map(str, sorted(unsigned(c))))


def main():
    expected = {
        3: [(4, 0), (0, 5)],
        4: [(4, 1), (0, 4)],
        5: [(3, 1), (1, 4)],
        6: [(3, 1), (1, 4)],
        7: [(3, 1), (1, 4)],
    }
    signs_checked = labels_checked = 0
    for k, t in product(range(3, 8), range(2)):
        b = t if k == 3 else 1 - t
        ids = sorted(set(range(1, 8)) - {k})
        start = assign(BLOCK, k if b else -k)
        (history, final), = list(outcomes(start))
        drop = k in [5, 6] and b == 0
        assert history == (("subsumed",) if drop else ())
        assert final == start - ({DECORATION} if drop else set())
        assert local_models(start, ids) == local_models(final, ids) == expected[k][t]
        pairs = paired(final)
        assert pairs == {frozenset(map(int, line)) for line in LINES if str(k) not in line}
        rest = sorted(show(c) for c in final if unsigned(c) not in pairs)
        print(k, t, b, expected[k][t], " ".join(rest), history)
        # Signs and variable permutations commute up to reindexing. Test the
        # two groups separately, with both choices of each exterior charge.
        for u, v in product(range(2), repeat=2):
            f = final | parity(1, 8, 9, u) | parity(2, 10, 11, v)
            assert not list(options(f))
            assert recover(f) == {1, 2}
            for signs in product([-1, 1], repeat=6):
                m = dict(zip(ids, signs))
                variant = {frozenset(x * m.get(abs(x), 1) for x in c) for c in f}
                assert recover(variant) == {1, 2}
                signs_checked += 1
            for order in permutations(ids):
                m = dict(zip(ids, order))
                variant = {frozenset(m.get(abs(x), abs(x)) * (1 if x > 0 else -1)
                                     for x in c) for c in f}
                assert recover(variant) == {m[1], m[2]}
                labels_checked += 1
    print("Sign changes tested:", signs_checked)
    print("Permutations tested:", labels_checked)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    main()
