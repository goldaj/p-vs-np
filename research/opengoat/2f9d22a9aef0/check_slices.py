"""Enumerate minimal-slice tuples; this is a finite audit, not the general proof."""
from itertools import product

valid_total = tested_total = 0
for d, t in ((2, 3), (2, 4), (3, 3)):
    points = list(product(range(d+1), repeat=t-1))
    omits = points[:]
    boxes = {a: sum(1 << i for i, p in enumerate(points)
                    if all(x != y for x, y in zip(a, p))) for a in omits}
    valid = tested = 0
    for A in product(omits, repeat=d+1):
        tested += 1
        B = [boxes[a] for a in A]
        U = 0
        for b in B:
            U |= b
        if any((u & ~ (B[i] | B[j])) for u in B
               for i in range(d+1) for j in range(i)):
            continue
        # The preceding is a direct line-condition test: every occupied point
        # lies in at least d of the d+1 slices.
        variable = [j for j in range(t-1) if len({a[j] for a in A}) > 1]
        assert len(variable) <= 1
        if variable:
            j = variable[0]
            assert len({a[j] for a in A}) == d+1
        valid += 1
    print(d, t, tested, valid)
    valid_total += valid
    tested_total += tested
print(f"{tested_total} slice arrays; {valid_total} satisfied the line rule")
