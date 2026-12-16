"""Search for violations of the rank bound over GF(2) for n = 0, 1, 2.

Represent a binary vector by an integer bit mask. A change of basis puts
a pair of n-spaces in coordinate form, one case per intersection dimension.
For each remaining C it suffices to test the largest permissible H and
the smallest d. This finite check is independent of the Lean proof.
"""
from collections import Counter
from itertools import combinations


def join(a, b):
    return frozenset(x ^ y for x in a for y in b)


def rank(space):
    d = len(space).bit_length() - 1
    assert len(space) == 1 << d
    return d


def audit(n):
    zero = frozenset([0])
    a = frozenset(range(1 << n))
    pairs = []
    for overlap in range(n + 1):
        b = frozenset(x << (n - overlap) for x in a)
        assert rank(a & b) == overlap
        pairs.append((b, join(a, b)))
    counted = set()
    distribution = Counter()
    other_cases = 0
    for basis in combinations(range(1, 1 << (3*n)), n):
        c = zero
        for v in basis:
            c = join(c, (0, v))
        if rank(c) != n or c in counted:
            continue
        counted.add(c)
        for b, ab in pairs:
            e = 3*n - rank(join(ab, c))
            h = ab & join(a, c) & join(b, c)
            if rank(h) > 2*e:
                raise AssertionError((n, a, b, c, e, h))
            if a & b == a & c == b & c == zero:
                distribution[e, rank(h)] += 1
            else:
                other_cases += 1
    # Gaussian binomial coefficients [3n choose n] over the binary field.
    assert len(counted) == [1, 7, 651][n]
    print(f"n={n}, all C={len(counted)}, admissible C={sum(distribution.values())}")
    assert sum(distribution.values()) + other_cases == (n + 1) * len(counted)
    print("counts by (defect, maximum rank)", sorted(distribution.items()))
    print("additional cases without pairwise disjointness", other_cases)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    for size in range(3):
        audit(size)
