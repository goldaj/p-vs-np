"""Independent exact check of groups.csv, without importing the generating code."""
import csv
from itertools import product
from math import gcd
from pathlib import Path

LAGS = tuple(product(range(1, 6), repeat=4))


def half(parity, lag):
    """Draw one parity of prescribed triangles over a finite window.

    Numeric order is C,B,A within a block. Bit i of edges[j] means i < j
    and there is an edge. Only vertices in blocks -5 through 1 are needed.
    """
    a, b, c, d = lag
    edges, repeated, parents = ([0] * 21 for _ in range(3))
    for t in range(-5, 7):
        if t % 2 != parity:
            continue
        v = 3 * (t + 5)
        for tip, x, y in (
            (v, v - 3*a + 2, v - 3*b + 1),
            (v + 1, v - 3*c + 2, v - 3*d),
            (v + 2, v + 1, v),
        ):
            if 15 <= tip < 21:
                parents[tip] = (1 << x) | (1 << y)
            for i, j in ((x, tip), (y, tip), (min(x, y), max(x, y))):
                if 0 <= i < j < 21:
                    repeated[j] |= edges[j] & (1 << i)
                    edges[j] |= 1 << i
    return edges, repeated, parents


def valid(left, right):
    x, dx, px = left
    y, dy, py = right
    for v in range(15, 21):
        # No edge incident to this prescribed tip can occur twice.
        if (dx[v] | dy[v] | (x[v] & y[v])) & (px[v] | py[v]):
            return False
        # The earlier neighbours must span exactly one edge.
        lower = x[v] | y[v]
        count = 0
        while lower:
            j = lower.bit_length() - 1
            lower ^= 1 << j
            count += ((x[j] | y[j]) & lower).bit_count()
        if count != 1:
            return False
    return True


def reduced_matrix(even, odd):
    """Use only the last five B and last five C values, since A = -B-C."""
    basis = [[int(i == j) for j in range(10)] for i in range(10)]
    bs, cs = basis[:5], basis[5:]
    for a, b, c, d in (even, odd):
        new_b = [x+y-z for x,y,z in zip(bs[c-1], cs[c-1], cs[d-1])]
        new_c = [x+y-z for x,y,z in zip(bs[a-1], cs[a-1], bs[b-1])]
        bs, cs = [new_b] + bs[:4], [new_c] + cs[:4]
    return bs + cs


def determinant_at(matrix, x):
    """Bareiss elimination on xI minus the reduced matrix."""
    a = [[(x if i == j else 0) - c for j, c in enumerate(row)]
         for i, row in enumerate(matrix)]
    sign, previous = 1, 1
    for i in range(9):
        if a[i][i] == 0:
            j = next((k for k in range(i+1, 10) if a[k][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i+1, 10):
            for k in range(i+1, 10):
                value = pivot * a[j][k] - a[j][i] * a[i][k]
                a[j][k], remainder = divmod(value, previous)
                if remainder:
                    raise ArithmeticError("inexact Bareiss step")
        previous = pivot
    return sign * a[-1][-1]


def eval_poly(poly, x):
    value = 0
    for c in poly:
        value = x * value + c
    return value


def schur(poly):
    """Test the strict 13/5 disk by real Schur reduction on 5^d P(13z/5)."""
    d = len(poly) - 1
    a = [c * 13**(d-i) * 5**i for i, c in enumerate(poly)]
    while len(a) > 1:
        if abs(a[-1]) >= abs(a[0]):
            return False
        b = [a[0]*x - a[-1]*y for x, y in zip(a[:-1], reversed(a))]
        factor = gcd(*b)
        a = [v // factor for v in b]
    return a[0] != 0


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def read_table():
    table, seen, exceptional = {}, set(), {}
    with Path(__file__).with_name("groups.csv").open(encoding="utf-8", newline="") as file:
        for row in csv.DictReader(file):
            poly = tuple(int(row[f"c{i}"]) for i in range(16))
            require(poly not in seen and poly[0] == 1 and not any(poly[-5:]), poly)
            seen.add(poly)
            if row["radius"] == "below 13/5":
                require(schur(poly), poly)
            else:
                label = row["radius"]
                require(label in ("maximum", "second") and label not in exceptional, label)
                exceptional[label] = poly
                # Both polynomials are monic of degree 15. Fifteen evaluations suffice.
                for x in range(15):
                    target = (x**9 * (x-1)**2 * (x**4-x**3-3*x**2-3*x-1)
                              if label == "maximum" else x**11 * (x-1)**2 * (x**2+3*x+1))
                    require(eval_poly(poly, x) == target, (label, x))
            pairs = row["even/odd"].split()
            require(len(pairs) == int(row["count"]) > 0, poly)
            for token in pairs:
                pair = tuple(tuple(map(int, half)) for half in token.split("/"))
                require(pair not in table, pair)
                table[pair] = poly
    require(len(exceptional) == 2, exceptional)
    return table, len(seen)


def main():
    table, groups = read_table()
    even = {lag: half(0, lag) for lag in LAGS}
    odd = {lag: half(1, lag) for lag in LAGS}
    for e, o in product(LAGS, repeat=2):
        require(valid(even[e], odd[o]) == ((e, o) in table), (e, o))
    print("Window test passed for", len(LAGS)**2, "ordered pairs.", flush=True)
    for (e, o), poly in table.items():
        require(e in even and o in odd, (e, o))
        matrix = reduced_matrix(e, o)
        # Compare monic degree-10 polynomials at ten distinct integers.
        for x in range(-4, 6):
            require(determinant_at(matrix, x) == eval_poly(poly[:-5], x), (e, o, x))
    print("Verified", len(table), "characteristic polynomials in", groups, "groups.")
    print("Both exceptional factorizations and all remaining Schur tests passed.")


if __name__ == "__main__":
    main()
