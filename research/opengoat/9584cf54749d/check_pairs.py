"""Enumerate the positive factorizations in the pair constraints."""
def factors(n):
    return [(u, n // u) for u in range(1, n + 1) if n % u == 0]


def rows():
    for u, v in factors(4):
        for a, b in factors(8):
            d, e = a - u, b - v
            if d % 3 and e:
                yield u, v, d, e


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    solutions = list(rows())
    assert solutions == [(1, 4, 7, -3), (2, 2, -1, 6), (4, 1, -2, 3)]
    for u, v, d, e in solutions:
        assert u * v == 4 and (u + d) * (v + e) == 8
        print(f"u={u} v={v} d={d} e={e}")
