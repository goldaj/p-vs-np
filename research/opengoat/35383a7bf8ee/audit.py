"""Exact period-two spectral audit. Python 3.10+ and the standard library only."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import csv

LAGS = tuple(product(range(1, 6), repeat=4))
DIM = 15
# Coefficients in descending order. These include the zero eigenvalues.
TOP = (1, -3, 0, 2, 2, -1, -1) + (0,) * 9
SECOND = (1, 1, -4, 1, 1) + (0,) * 11
IDENTITY = tuple(tuple(int(i == j) for j in range(DIM)) for i in range(DIM))


def triangles(t, lags):
    """Triples in (A, B, C) order, indexed by the colour of the last vertex."""
    a, b, c, d = lags
    return ((t, t, t), (t - c, t, t - d), (t - a, t - b, t))


def legal(even, odd):
    """Take orbits under simultaneous translation by two blocks."""
    prescribed = set()
    # Each edge remembers whether every occurrence is opposite a tip.
    ab, ac, bc = {}, {}, {}
    for tip, (i, j, k) in enumerate(triangles(0, even) + triangles(1, odd)):
        p, u, v = i % 2, j - i, k - i
        prescribed.add((p, u, v))
        # Vertex numbers 0,1,2 denote A,B,C. A shared edge must always
        # have the opposite vertex as tip, including its first occurrence.
        for edges, key, opposite in (
            (ab, (p, u), 2), (ac, (p, v), 1), (bc, (j % 2, v - u), 0)
        ):
            base = tip % 3 == opposite
            if key in edges and not (base and edges[key]):
                return False
            edges[key] = base
    # Close all triangles, joining AB and AC at their A vertex.
    for p, u in ab:
        for q, v in ac:
            if p == q and ((p + u) % 2, v - u) in bc and (p, u, v) not in prescribed:
                return False
    return True


def negative_sum(x, y):
    return tuple(-a - b for a, b in zip(x, y))


def advance(rows, lags):
    """Left multiply by one block, newest triple first, in A,B,C order."""
    a, b, c, d = lags
    new_c = negative_sum(rows[3 * a - 3], rows[3 * b - 2])
    new_b = negative_sum(rows[3 * c - 3], rows[3 * d - 1])
    new_a = negative_sum(new_b, new_c)
    return (new_a, new_b, new_c) + rows[:-3]


def characteristic(even, odd):
    """Newton identities from traces of T^j, no floating point eigensolver."""
    rows = IDENTITY
    coefficients = [1]
    traces = []
    for j in range(1, DIM + 1):
        rows = advance(advance(rows, even), odd)
        traces.append(sum(rows[i][i] for i in range(DIM)))
        total = sum(c * s for c, s in zip(coefficients, reversed(traces)))
        quotient, remainder = divmod(-total, j)
        if remainder:
            raise ArithmeticError("nonintegral characteristic coefficient")
        coefficients.append(quotient)
    return tuple(coefficients)


def graeffe(poly):
    """Coefficients of the monic polynomial whose roots are the old roots squared."""
    result = [0] * len(poly)
    for i, a in enumerate(poly):
        for j in range(i % 2, len(poly), 2):
            result[(i + j) // 2] += (-1 if i % 2 else 1) * a * poly[j]
    return tuple(result)


def inside(poly, numerator, denominator):
    """Strict leading-term dominance at radius numerator/denominator."""
    d = len(poly) - 1
    return numerator**d > sum(
        abs(c) * numerator ** (d - i) * denominator**i
        for i, c in enumerate(poly[1:], 1) if c
    )


def certificate(poly, limit=3):
    """Certify that every root lies in the open disk of radius 13/5."""
    numerator, denominator = 13, 5
    for r in range(limit + 1):
        if inside(poly, numerator, denominator):
            return r
        poly = graeffe(poly)
        numerator, denominator = numerator**2, denominator**2
    raise ArithmeticError(f"unresolved polynomial {poly} at depth {limit}")


def audit():
    groups = defaultdict(list)
    for e, o in product(LAGS, repeat=2):
        if legal(e, o):
            groups[characteristic(e, o)].append((e, o))
    return groups


def format_pair(pair):
    return "/".join("".join(map(str, lags)) for lags in pair)


def summarize(groups):
    counts = Counter()
    records = []
    for poly, pairs in sorted(groups.items()):
        if poly == TOP:
            category, r = "maximum", ""
        elif poly == SECOND:
            category, r = "second", ""
        else:
            category, r = "below 13/5", certificate(poly)
            counts[r] += 1
        records.append((len(pairs), category, r, *poly, " ".join(map(format_pair, pairs))))
    print("ordered pairs", len(LAGS)**2, "legal", sum(map(len, groups.values())))
    print("characteristic polynomials", len(groups), "certificate depths", sorted(counts.items()))
    for label, poly in (("maximum", TOP), ("second", SECOND)):
        print(label, len(groups[poly]), *map(format_pair, groups[poly]))
    return records


def write_csv(records, path):
    with path.open("w", newline="", encoding="utf-8") as file:
        output = csv.writer(file, lineterminator="\n")
        output.writerow(["count", "radius", "squarings", *(f"c{i}" for i in range(DIM + 1)), "even/odd"])
        output.writerows(records)


if __name__ == "__main__":
    write_csv(summarize(audit()), Path(__file__).with_name("groups.csv"))
