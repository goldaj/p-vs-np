"""Exact crossed ranks, with all pivots units over the integers."""
from itertools import product
A = [[1,0,0,0], [0,0,1,0], [0,0,0,1], [0,0,0,0]]
B = [[0,1,0,0], [0,0,0,0], [0,0,1,0], [0,0,0,1]]
pairs = list(product(range(4), repeat=2))
def pivots(transpose):
    rows = []
    for i,k in pairs:
        row = []
        for j,l in pairs:
            s,t = (l,k) if transpose else (k,l)
            row.append(A[i][j]*A[s][t] + B[i][j]*B[s][t])
        rows.append(row)
    cols = []
    for c in range(16):
        k = len(cols)
        p = next((p for p in range(k,16) if rows[p][c]), None)
        if p is None:
            continue
        rows[k], rows[p] = rows[p], rows[k]
        inv = rows[k][c]
        assert abs(inv) == 1
        for p in range(k+1,16):
            coef = rows[p][c]*inv
            rows[p] = [x-coef*y for x,y in zip(rows[p],rows[k])]
        cols.append(c)
    assert not any(any(row) for row in rows[len(cols):])
    return cols
assert pivots(False) == [0,2,3,7,8,9,10,11,13,14,15]
assert pivots(True) == [0,1,2,4,8,9,10,11,12,13,14,15]
print("Crossed ranks 11 and 12; all pivots are units.")
