"""Test the emitted proofs. No packages beyond Python 3.10+ are needed."""
from copy import deepcopy
from itertools import combinations
from random import Random

from tree_trace import (Instance, Writer, bit, block, clean, component, ladder,
                        literals, merge_tree, pin, verify)


def check_pins():
    for first in (1, 2):
        second = 3-first
        for sign in (-1, 1):
            partial, _ = clean(pin(block(0), sign*first))
            assert literals(partial) == {s*x for s in (-1, 1) for x in range(1, 8) if x != first}
            bad, _ = clean(pin(partial, -sign*second))
            assert literals(bad) == {s*x for s in (-1, 1) for x in range(3, 8)}
            equal = pin(partial, sign*second)
            for x in range(3, 8):
                equal = pin(equal, sign*x if x == 3 else -sign*x)
            assert not equal


def invalid_examples():
    g = Instance(ladder(5))
    p, _ = Writer(g).run()
    i = p["root"]
    assert p["nodes"][i][0] == "branch"
    for bad in (("empty",), ("unit", 1, i-1), ("branch", 1, i, i),
                ("branch", p["nodes"][i][1], p["nodes"][i][2], p["nodes"][i][2])):
        q = deepcopy(p)
        q["nodes"][i] = bad
        try:
            verify(g.initial, **q)
        except AssertionError:
            continue
        raise AssertionError("checker accepted a bad trace")


def actual_leaf():
    """Two ancestor histories give the same forced units in a K3,3 child."""
    left = {0, 1, 3}
    cross = [(0, 4), (0, 5), (1, 4), (1, 5), (2, 3)]
    inner = [(0, 3), (1, 3), (2, 4), (2, 5)]
    # Nodes 7 and 9 have leaves {0,1,3} and {2,4,5} respectively.
    g = Instance(dict(tree=[(0, 3), (6, 1), (2, 4), (8, 5), (7, 9)],
                      edges=cross+inner, ones=[3]))
    assert g.width == 5

    def restrict(values):
        f = g.initial
        units = []
        for i, t in enumerate(values):
            for j in (1, 2):
                v = bit(i, j)
                assert {v, -v} <= literals(f)
                f, steps = clean(pin(f, v if t else -v))
                assert frozenset() not in f
                units.extend(row[1] for row in steps if row[0] == "unit")
        part = component(f, bit(5, 3))
        leaf = {x for x in units if abs(x) in (bit(5, 1), bit(6, 1))}
        assert len(leaf) == 2
        return part, leaf

    a, la = restrict([0, 0, 0, 0, 0])
    b, lb = restrict([1, 1, 0, 0, 0])
    c, lc = restrict([1, 0, 1, 0, 0])
    assert la == lb == {-bit(5, 1), -bit(6, 1)}
    assert lc == {-x for x in la}
    assert a == b == clean(g.formula(left, {5, 6}, g.charge))[0] and c != a
    _, counts = Writer(g).run()
    assert counts[-1] > 0
    print("explicit K3,3 example", len(a), "clauses", *counts)


def exercise(edges, n, reps, rng):
    count = 0
    hits = 0
    for run in range(reps):
        order = list(range(n))
        rng.shuffle(order)
        tree = merge_tree(order, balanced=bool(run % 2))
        if run >= 2:
            tree = []
            active = list(order)
            while len(active) > 1:
                rng.shuffle(active)
                tree.append((active.pop(), active.pop()))
                active.append(n+len(tree)-1)
        permutation = list(edges)
        rng.shuffle(permutation)
        permutation = [(u, v) if rng.getrandbits(1) else (v, u) for u, v in permutation]
        for j in range(1, n, 2):
            for ones in combinations(range(n), j):
                if n > 6 and rng.randrange(65):
                    continue
                _, stats = Writer(Instance(dict(tree=tree, edges=permutation, ones=ones))).run()
                hits += stats[-1]
                count += 1
    print("vertices", n, "verified", count, "changed exits with leaves", hits)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    check_pins()
    invalid_examples()
    actual_leaf()
    rng = Random(5401)
    exercise(list(combinations(range(4), 2)), 4, 3, rng)
    exercise([(i, j) for i in range(3) for j in range(3, 6)], 6, 2, rng)
    # Subdivide one edge in each of two K4s, then join the new vertices.
    side = [e for e in combinations(range(4), 2) if e != (0, 1)] + [(0, 4), (1, 4)]
    bridge = side + [(a+5, b+5) for a, b in side] + [(4, 9)]
    exercise(bridge, 10, 4, rng)
    print("m paired width states nodes hits leaf-hits different-exits both")
    for paired, cases in ((True, (5, 6, 7, 8, 10, 12)), (False, (5, 6))):
        for m in cases:
            _, counts = Writer(Instance(ladder(m, paired))).run()
            if paired:
                assert counts[0] == 4 and counts[1] <= 16*m and counts[-1] > 0
            print(m, paired, *counts)
