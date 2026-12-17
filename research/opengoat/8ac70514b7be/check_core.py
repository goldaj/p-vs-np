"""Finite checks for the pure-core stability argument. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import chain, product
from math import comb, factorial, perm


def exponential(x):
    """Enclose exp(x) for rational x >= 0 by a series and geometric tail."""
    assert 0 <= x < 82
    s = sum((x**k / Q(factorial(k)) for k in range(81)), Q())
    return s, s + x**81 / Q(factorial(81)) / (1 - x / Q(82))


def constants():
    lo = lambda x: exponential(x)[0]
    hi = lambda x: exponential(x)[1]
    # First 2% deletion set and the incident-clause tail.
    assert lo(5) > 100 and Q(15, 2) * Q(98, 100)**2 > 6
    assert lo(4) > 50 and Q(3, 10) * hi(Q(11, 10)) < 1
    # Mean, marked-bin generating function, supply MGF.
    a = Q(59, 10)
    assert a / (1 - 1 / lo(a)) < 6
    assert a * hi(Q(8, 100)) / (lo(a) - 1) < Q(1, 50)
    assert 8 * (hi(Q(1, 10)) - 1) < Q(9, 10)
    assert hi(Q(9, 10)) / (1 - 1 / lo(a)) < lo(1)
    # Loss and seed exponents for every log(1/alpha) >= 9.
    assert 2 * hi(1) / 25 < Q(1, 4)
    assert 25 * hi(3) < 625
    assert hi(9) < 10000 and 6250 * 9 < lo(18)
    assert hi(Q(13, 10)) < 4
    assert 4 * hi(1) * 10000 < lo(12)
    print("rational exponential bounds passed")


def positions():
    total = 0
    for b in range(31):
        for a in range(b + 1):
            for d in range(b + 1):
                assert perm(a, d) * b**d <= perm(b, d) * a**d
                total += 1
    print("sampling inequalities", total)


def internal(F, X):
    return tuple(i for i, c in enumerate(F) if all(u // 2 in X for u in c))


def peel(F, X):
    while True:
        J = internal(F, X)
        seen = set(chain.from_iterable(F[j] for j in J))
        Y = frozenset(v for v in X if 2*v in seen and 2*v+1 in seen)
        if X == Y:
            return X, J
        X = Y


def validate(F, X):
    """All nonempty seed sets, cascading orders and missing polarities."""
    out = Counter()
    triples = tuple(map(frozenset, F))
    pool = set(chain.from_iterable(triples))

    def visit(gone, marked):
        supply = {u for u in pool if u // 2 in gone} - marked
        places = {(i, j) for i, c in enumerate(F) for j in range(3)
                  if any(c[k] in supply for k in range(3) if k != j)}
        L = sum(u in supply for c in F for u in c)
        needs = {(i, j) for i, c in enumerate(F) for j, u in enumerate(c) if u in marked}
        assert needs <= places and len(places) <= 2 * L
        assert all(any(u in c for c in triples) for u in marked)
        if marked:
            out["prefixes"] += 1
            if any(sum(u in marked for u in c) == 2 for c in F):
                out["shared"] += 1
        Y = X - gone
        seen = set(chain.from_iterable(F[j] for j in internal(F, Y)))
        for v in Y:
            for u in (2*v, 2*v+1):
                if u not in seen:
                    if u ^ 1 not in seen:
                        out["isolated"] += 1
                    visit(gone | {v}, marked | {u})

    for mask in range(1, 1 << (max(X) + 1)):
        seeds = frozenset(v for v in X if mask >> v & 1)
        if seeds and sum(1 << v for v in seeds) == mask:
            visit(seeds, frozenset())
    return out


def exhaustive(n, m):
    """Enumerate ordered triples with replacement, including tautologies."""
    groups = defaultdict(Counter)
    used = set()
    stats = Counter()
    for seq in product(range(2*n), repeat=3*m):
        F = tuple(seq[j:j+3] for j in range(0, 3*m, 3))
        X, J = peel(F, frozenset(range(n)))
        inside = tuple(F[i] for i in J)
        groups[X, J][inside] += 1
        if X and inside not in used:
            used.add(inside)
            stats.update(validate(inside, X))
    for (X, J), copies in groups.items():
        # Conditional on core variables X and internal clause indices J,
        # every onto assignment to the 2|X| bins must occur equally often.
        k = 2 * len(X)
        onto = sum((-1)**i * comb(k, i) * (k-i)**(3*len(J)) for i in range(k+1))
        assert len(copies) == onto and len(set(copies.values())) == 1
    assert stats["shared"] and stats["isolated"] and stats["prefixes"]
    print("n", n, "m", m, "slot strings", (2*n)**(3*m), "groups", len(groups),
          "distinct nonempty cores", len(used), dict(stats))


if __name__ == "__main__":
    constants()
    positions()
    exhaustive(3, 2)
