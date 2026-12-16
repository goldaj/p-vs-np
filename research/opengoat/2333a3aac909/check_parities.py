"""Test the four-bit parity identity independently on every monomial.

The eight coefficient bits of one coordinate are ordered A,C,B,D,X,Y,U,V.
Bit s of the truth table is its value at the four-bit input s.
"""
from itertools import product


def table(row):
    mask = 0
    for s in range(16):
        a, c, b, d = ((s >> j) & 1 for j in range(4))
        terms = a, c, b, d, a*b, c*d, a*d, c*b
        value = sum(r*t for r, t in zip(row, terms)) % 2
        mask |= value << s
    return mask


def parity(mask):
    return mask.bit_count() & 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    rows = {r: table(r) for r in product((0, 1), repeat=8)}
    assert parity(0xFFFF) == 0  # constant
    assert all(parity(v) == 0 for v in rows.values())  # linear terms
    counts = [0, 0]
    for i, wi in rows.items():
        xi, yi, ui, vi = i[4:]
        for j, wj in rows.items():
            xj, yj, uj, vj = j[4:]
            expected = (xi*yj + yi*xj + ui*vj + vi*uj) % 2
            assert parity(wi & wj) == expected
            counts[expected] += 1
    print(len(rows), "linear rows,", sum(counts), "ordered quadratic tests,",
          counts, "by parity")
