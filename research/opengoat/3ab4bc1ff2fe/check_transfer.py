"""Finite transfer checks. No external dependencies."""
from collections import Counter
from decimal import Decimal as D, localcontext
from itertools import combinations, product
from math import comb


def encode(triple, sign):
    plus = sum(1 << v for v, b in zip(triple, sign) if b)
    minus = sum(1 << v for v, b in zip(triple, sign) if not b)
    return plus, minus


def peel(f, available):
    while True:
        plus = minus = 0
        for p, q in f:
            if (p | q) & ~available == 0:
                plus |= p
                minus |= q
        reduced = plus & minus
        if available == reduced:
            return reduced
        available = reduced


def exhaustive():
    clauses = [encode(t, s) for t in combinations(range(4), 3)
               for s in product((False, True), repeat=3)]
    assert len(clauses) == len(set(clauses)) == 32
    # Delete one fixed vertex, leaving eight of the 32 signed clauses.
    by_word = Counter()
    checks = 0
    for f in product(clauses, repeat=3):
        base = peel(f, 15)
        assert base == peel(set(f), 15)
        assert peel(f[:1], 15) & ~peel(f[:2], 15) == 0
        assert peel(f[:2], 15) & ~base == 0
        for keep in range(16):
            assert peel(f, base & keep) == peel(f, keep)
            checks += 1
        word = tuple(c for c in f if (c[0] | c[1]) < 8)
        by_word[word] += 1
    for j in range(4):
        counts = [v for w, v in by_word.items() if len(w) == j]
        assert len(counts) == 8**j
        assert set(counts) == {comb(3, j) * 24**(3-j)}
    print("ordered formulas", 32**3, "deletion checks", checks,
          "retained words", len(by_word))


def estimates():
    # The iteration starts above the largest fixed point. The appendix
    # bounds the derivative in the invariant interval by 1/10.
    with localcontext() as ctx:
        ctx.prec = 48
        assert 18 * D("-5.4").exp() < D(".1")
        assert (1 - D("-5.4").exp())**2 > D(".9")
        for a in map(D, ("4.875", "5", "5.125")):
            lam = a * 3 / 2
            t = D(1)
            for _ in range(32):
                y = (1 - (-lam*t).exp())**2
                assert D(".9") <= y <= t
                t = y
            print("density", a, "core fraction", t.quantize(D("1e-14")))


if __name__ == "__main__":
    exhaustive()
    estimates()
