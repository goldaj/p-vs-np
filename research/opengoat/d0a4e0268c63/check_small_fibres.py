"""Finite check of the Boolean Hilbert/downset argument; no external dependencies."""
from itertools import combinations
from math import comb

def rank(rows, p):
    work = [row[:] for row in rows]
    if not work:
        return 0
    q = 0
    for j in range(len(work[0])):
        pivot = next((i for i in range(q, len(work)) if work[i][j] % p), None)
        if pivot is None:
            continue
        work[q], work[pivot] = work[pivot], work[q]
        inv = pow(work[q][j] % p, -1, p)
        work[q] = [(x * inv) % p for x in work[q]]
        for i in range(q + 1, len(work)):
            factor = work[i][j] % p
            work[i] = [(x - factor * y) % p for x, y in zip(work[i], work[q])]
        q += 1
        if q == len(work):
            break
    return q

def evaluate(A, monos):
    return [[int(s & point == s) for s in monos] for point in A]

trials = implications = sharpened = 0
for k in range(4):
    cube = range(1 << k)
    graded = sorted(cube, key=lambda x: (x.bit_count(), x))
    for f in range(1 << len(cube)):
        A = [a for a in cube if f >> a & 1]
        for p in (2, 3, 7):
            D = []
            for s in graded:
                if rank(evaluate(A, D + [s]), p) > len(D):
                    D.append(s)
            assert len(D) == len(A)
            assert all(t in D for s in D for t in cube if t & s == t)
            for d in range(k + 1):
                V = [s for s in graded if s.bit_count() <= d]
                assert rank(evaluate(A, V), p) == sum(s.bit_count() <= d for s in D)
            h2 = rank(evaluate(A, [s for s in graded if s.bit_count() <= 2]), p)
            for r in range(1, k // 2 + 1):
                if 4**r * len(A) > 3**r * (1 << k):
                    implications += 1
                    h = k - 2*r + 2
                    assert h2 >= comb(k - 2*r, 2)
                    assert h2 >= 1 + h + comb(h, 2)
                    sharpened += 1
            trials += 1

assert rank(evaluate([0, 3, 5, 6], [0, 1, 2, 4]), 2) == 3
assert rank(evaluate([0, 3, 5, 6], [0, 1, 2, 4]), 3) == 4
print(f"{trials} family/field cases; {implications} strict-density cases; {sharpened} sharpened bounds passed")
