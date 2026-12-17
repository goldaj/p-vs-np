"""Test the emitted proofs. No packages beyond Python 3.10+ are needed."""
from copy import deepcopy
from itertools import combinations
from random import Random

from chord_trace import Instance, Writer, block, clean, ladder, literals, pin, verify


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


def exercise(edges, n, reps, rng):
    count = 0
    for _ in range(reps):
        order = list(range(n))
        rng.shuffle(order)
        permutation = list(edges)
        rng.shuffle(permutation)
        permutation = [(u, v) if rng.getrandbits(1) else (v, u) for u, v in permutation]
        for j in range(1, n, 2):
            for ones in combinations(range(n), j):
                if n > 6 and rng.randrange(65):
                    continue
                Writer(Instance(dict(order=order, edges=permutation, ones=ones))).run()
                count += 1
    print("vertices", n, "verified", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    check_pins()
    invalid_examples()
    rng = Random(5401)
    exercise(list(combinations(range(4), 2)), 4, 3, rng)
    exercise([(i, j) for i in range(3) for j in range(3, 6)], 6, 2, rng)
    # Subdivide one edge in each of two K4s, then join the new vertices.
    side = [e for e in combinations(range(4), 2) if e != (0, 1)] + [(0, 4), (1, 4)]
    bridge = side + [(a+5, b+5) for a, b in side] + [(4, 9)]
    exercise(bridge, 10, 4, rng)
    print("m paired edge-width vertex-width states nodes references")
    for paired, cases in ((True, (5, 6, 7, 8, 10, 12)), (False, (5, 6))):
        for m in cases:
            _, counts = Writer(Instance(ladder(m, paired))).run()
            if paired:
                assert counts[0:2] == (5, 4) and counts[2] <= 16*m
            print(m, paired, *counts)
