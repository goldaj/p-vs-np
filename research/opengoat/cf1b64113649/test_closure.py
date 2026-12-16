"""Exact middle and full-cap tests on AG(2,5). Run with Python 3.10+."""
from collections import Counter
import sys

MASK = (
    34636833, 35719234, 37884036, 42213640, 50872848,
    69345793, 71581730, 76022852, 83921032, 68227344,
    138938625, 142643714, 151068708, 135413832, 136578192,
    276906113, 285345026, 269748740, 271061032, 272670800,
    553914433, 538452098, 539017476, 541132296, 545392688,
)
ROWS, COLS = (1 << 25) - 1, (1 << 30) - 1


def verify_geometry():
    for x in range(5):
        for y in range(5):
            lines = [5 * m + (y - m * x) % 5 for m in range(5)] + [25 + x]
            assert MASK[5 * x + y] == sum(1 << j for j in lines)


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def columns(s):
    union = 0
    for i in bits(s):
        union |= MASK[i]
    return COLS ^ union


def rows(t):
    return sum(1 << i for i, blocked in enumerate(MASK) if not (blocked & t))


def meets(all_bits, family):
    # After k generators the set consists of all subfamily intersections.
    family_meets = {all_bits}
    for b in family:
        family_meets.update({s & b for s in family_meets})
    return family_meets


def shape(x, c):
    return x.bit_count(), c.bit_count()


def area(x, c):
    h, w = shape(x, c)
    return h * w


def audit(p):
    flag = 1 << p
    allowed_rows = ROWS ^ flag
    full = meets(ROWS, (rows(1 << j) for j in range(30))) - {0, ROWS}
    original, projected, trimmed = Counter(), set(), set()
    for s in full:
        c = columns(s)
        assert c
        x = s & allowed_rows
        a = area(x, c)
        if a < 45:
            continue
        original[shape(s, c), bool(s & flag)] += 1
        assert (x, c) not in projected
        projected.add((x, c))
        more = columns(x)
        assert c & more == c
        if c != more:
            assert s & flag and x in full and 45 <= a < area(x, more) <= 50
            trimmed.add((x, c))
        else:
            assert (rows(c) & allowed_rows) == x
    kept = projected - trimmed
    assert all((x, columns(x)) in kept for x, _ in trimmed)

    # Rebuild on the 24-row board in the other direction. Its closed
    # column sets are intersections of individual surviving row masks.
    direct = set()
    for c in meets(COLS, (COLS ^ MASK[i] for i in bits(allowed_rows))):
        x = rows(c) & allowed_rows
        if area(x, c) >= 45:
            direct.add((x, c))
    assert direct == kept

    mid = {z for z in projected if area(*z) <= 50}
    maxima = mid - trimmed
    shapes = lambda rectangles: Counter(shape(*z) for z in rectangles)
    print("free row", p, "original closed nonempty", len(full))
    print("surviving area >=45 by original shape and membership of free row")
    for key, n in sorted(original.items()):
        print(key, n)
    print("surviving shapes: original middle / removed / maximal middle")
    a, b, d = map(shapes, (mid, trimmed, maxima))
    for k in sorted(a):
        print(k, a[k], b[k], d[k])
    print("middle", len(mid), "removed", len(trimmed), "maximal", len(maxima))
    print("other cap tests", sorted(shapes(kept - maxima).items()))
    print("full cap after pruning", len(kept))
    print("removed shapes and their unique replacements",
          sorted(Counter((shape(x, c), shape(x, columns(x))) for x, c in trimmed).items()))
    x, c = min(trimmed)
    print("example rows before deletion", list(bits(x | flag)),
          "columns", list(bits(c)), "gained by replacement", list(bits(columns(x) ^ c)))
    for k in sorted({area(*z) for z in kept}):
        rate = 3000 // k + 1
        assert rate <= 68 and (k - 1) * rate <= 3000 < k * rate
        print("necessity: area", k, "unit price", rate,
              "other load at most", (k - 1) * rate, "own load", k * rate)

    assert len(full) == 360905
    assert len(projected) == 75240 and len(mid) == 74480
    assert b == {(5, 9): 240}
    assert d == {(3, 15): 1760, (4, 12): 5460, (5, 9): 24000,
                 (5, 10): 5280, (6, 8): 13680, (7, 7): 8640,
                 (8, 6): 7140, (9, 5): 7920, (10, 5): 360}
    assert shapes(kept - maxima) == {(6, 9): 760}
    assert len(maxima) == 74240 and len(kept) == 75000


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    verify_geometry()
    point = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    assert 0 <= point < 25
    audit(point)
