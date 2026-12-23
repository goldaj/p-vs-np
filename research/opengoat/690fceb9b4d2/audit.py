"""Cross-check the signs for very small same-order matchgate tables.

Only Python's standard library is needed. The exhaustive stage is the
sign count. The other tables here are examples, not a classification.
"""
from functools import cache
from itertools import product
from random import Random


def epsilon(j):
    return (-1) ** (j * (j - 1) // 2)


def sign_counts(k):
    n = 1 << k
    best = 0
    for b in range(n):
        pos = sum(epsilon(i.bit_count()) * (-1) ** ((i & b).bit_count()) > 0
                  for i in range(n))
        for negative in (pos, n - pos):
            assert 2 * negative <= n + (1 << ((k + 1) // 2))
            if negative < n:
                best = max(best, negative + 1)
    assert best == (2 if k == 1 else 1 + n // 2 + (1 << ((k - 1) // 2)))
    return best


def bits(mask):
    while mask:
        first = mask & -mask
        yield first.bit_length() - 1
        mask ^= first


def pf_table(a):
    @cache
    def pf(b):
        if not b:
            return 1
        i = next(bits(b))
        rest = b ^ (1 << i)
        return sum((-1) ** r * a[i][j] * pf(rest ^ (1 << j))
                   for r, j in enumerate(bits(rest)))
    return [pf(x) for x in range(1 << len(a))]


def minor(b, rows, cols):
    if not rows:
        return int(not cols)
    i = next(bits(rows))
    return sum((-1) ** r * b[i][j] *
               minor(b, rows ^ (1 << i), cols ^ (1 << j))
               for r, j in enumerate(bits(cols)))


def table_trial(k, rng):
    n = 1 << k
    # A skew within-block form, the same on both sides, and a symmetric
    # cross block. No nonsingularity is imposed.
    a = [[0] * k for _ in range(k)]
    b = [[0] * k for _ in range(k)]
    for i in range(k):
        for j in range(i + 1, k):
            a[i][j] = rng.randrange(-3, 4)
            a[j][i] = -a[i][j]
        for j in range(i, k):
            b[i][j] = b[j][i] = rng.randrange(-3, 4)
    t = pf_table([r + s for r, s in zip(a, b)] +
                 [[-x for x in s] + r for r, s in zip(a, b)])
    u = pf_table(a)

    def wedge(row, sub):
        rest = row ^ sub
        inversions = sum(i > j for i in bits(rest) for j in bits(sub))
        return (-1) ** inversions * u[rest]

    def entry(x, y):
        return sum(wedge(x, i) * epsilon(i.bit_count()) * minor(b, i, j) * wedge(y, j)
                   for i in range(n) if i & x == i
                   for j in range(n) if j & y == j and i.bit_count() == j.bit_count())

    for x, y in product(range(n), repeat=2):
        v = t[x + n*y]
        assert v == t[y + n*x] == entry(x, y)
        # Compare the two surviving positions of the possible minimum
        # distance identity. The other terms need not vanish in a sample.
        d = x ^ y
        for i in bits(d):
            f = 1 << i
            l, r = (x ^ f) + n*y, (y ^ f) + n*x
            terms = [(-1) ** j * t[l ^ (1 << m)] * t[r ^ (1 << m)]
                     for j, m in enumerate(bits(l ^ r))]
            assert sum(terms) == 0
            j = (d & (f - 1)).bit_count()
            assert terms[j] == (-1) ** j * v**2
            assert terms[j+d.bit_count()] == (-1) ** (j + d.bit_count()) * t[l ^ (f*n)]**2


def determinant(a):
    # Cofactor expansion with an explicit row sign. The blocks have size four.
    if not a:
        return 1
    return sum((-1) ** j * x * determinant([r[:j] + r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]) if x)


def trial_three(rng):
    # Independent row and column blocks, no symmetry. Simultaneous
    # translations of the 64 addresses check both parity orientations.
    a = [[0] * 6 for _ in range(6)]
    for i in range(6):
        for j in range(i + 1, 6):
            a[i][j] = rng.randrange(-4, 5)
            a[j][i] = -a[i][j]
    f = pf_table(a)
    even = [0, 6, 5, 3]
    odd = [7 ^ x for x in even]
    d = [1, -1, 1, -1]
    for shift in range(64):
        left, right = (odd, even) if shift.bit_count() & 1 else (even, odd)
        x = [[f[(i + 8*j) ^ shift] for j in left] for i in even]
        y = [[f[(i + 8*j) ^ shift] for j in right] for i in odd]
        scalar = sum(d[i] * x[i][0] * y[i][0] for i in range(4))
        for i, j in product(range(4), repeat=2):
            assert sum(x[i][k] * d[k] * y[j][k] for k in range(4)) == (
                scalar * d[i] if i == j else 0)
        det = determinant(x) * determinant(y)
        assert det == scalar**4
        if shift == 0:
            baseline = det
        assert det == baseline


if __name__ == "__main__":
    rng = Random(690)
    print("q for k=1..9:", [sign_counts(k) for k in range(1, 10)])
    for k in range(1, 6):
        for _ in range(5):
            table_trial(k, rng)
    print("25 Pfaffian tables agree with the compound expansion and pivot signs.")
    for _ in range(12):
        trial_three(rng)
    print("768 translated tables satisfy the three-bit pairing and determinant identity.")
