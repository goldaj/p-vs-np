"""Exact arithmetic cross-check for the order-six rank-two generic obstruction."""
from fractions import Fraction
from itertools import permutations

X = (1, 3, 7, 10, 19, 23)
Y = (-2, -5, -9, -14, -21, -27)
A = [[Fraction(1, a-b) for b in Y] for a in X]
u, v = A[4][5], A[5][4]
M = []
for i,j in [(0,0), (0,1), (1,1), (1,2)]:
    a, b = A[i][4:6]
    c, d = A[4][j], A[5][j]
    k = A[i][j]
    M.append([k, -b*d, -a*c, -k*u*v+a*u*d+b*v*c])

def det(a):
    s = 0
    for p in permutations(range(len(a))):
        x = (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
        for i,j in enumerate(p):
            x *= a[i][j]
        s += x
    return s

def mod(q):
    return q.numerator*pow(q.denominator,-1,101)%101

assert list(map(lambda r:list(map(mod,r)),M)) == [[34,29,47,59],[17,80,79,16],[38,41,64,55],[59,99,26,21]]
D = det(M)
assert D and mod(D)==17
print(f"determinant = {D}; modulo 101 = {mod(D)}")
