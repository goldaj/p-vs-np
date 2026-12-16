"""Literal tagged scan edges crossing an isolated block of sixteen rows."""
from collections import Counter
from itertools import pairwise


def rows(n, r):
    for i in range(n):
        for j in sorted((i + d) % n for d in range(r)):
            yield i, j


def columns(n, r):
    for j in range(n):
        for i in sorted((j - d) % n for d in range(r)):
            yield i, j


def check(r, n):
    b = r - 2
    assert r >= 4 and n >= 128 * b
    a, other = 32 * b, 64 * b
    assert not a % 16 and not other % 16 and a + 16 <= other
    assert r <= a and other + 16 + r < n
    X = range(a, a + 16)
    tags = set()
    counts = Counter()
    for name, scan in [("R", rows(n, r)), ("C", columns(n, r))]:
        for p, (u, v) in enumerate(pairwise(scan)):
            if (u[0] in X) == (v[0] in X):
                continue
            tags.add((name, p))
            if name == "R":
                assert u[0] != v[0]
                counts["row"] += 1
            elif u[1] == v[1]:
                assert u[0] + 1 == v[0]
                counts["within"] += 1
            else:
                assert v[1] == u[1] + 1 and v[0] + b == u[0]
                counts["between"] += 1
        assert p + 2 == n * r
    assert counts == {"row": 2, "within": 2 * (r - 1), "between": 2 * min(16, b)}
    assert len(tags) == 2*r + 2 * min(16, b)
    if r >= 18:
        # Construct all candidate tags independently, from the rank intervals.
        expected = {("R", a*r - 1), ("R", (a + 16)*r - 1)}
        for j in range(a, a + r + 15):
            lo = max(a, j - r + 1)
            hi = min(a + 15, j)
            assert lo <= hi
            expected.add(("C", j*r + lo - (j - r + 1) - 1))
            expected.add(("C", j*r + hi - (j - r + 1)))
        assert tags == expected and len(tags) == 2*r + 32
    assert (len(tags) < 4*r - 8) == (r >= 21)
    if (r, n) == (21, 2432):
        print("First strict case at the minimum n")
        print("Rows:", X, "and", range(other, other + 16))
        print("Crossings:", dict(counts), "total:", len(tags), "requested:", 4*r - 8)
        print("Sorted tags (zero-based position of earlier endpoint):")
        print(" ".join(f"{scan}{pos}" for scan, pos in sorted(tags)))
    return len(tags)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    for width in [4, 9, 16, 17, 18, 19, 20, 21, 22, 25, 32, 40, 64]:
        side = 128 * (width - 2)
        assert check(width, side) == check(width, side + 1)
    print("All 26 instances passed.")
