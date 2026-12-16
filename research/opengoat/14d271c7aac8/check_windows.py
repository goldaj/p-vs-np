"""Search for counterexamples to the monotone-window projection criterion.

All interval endpoints are dyadic. Arithmetic is exact. The unique root in
(0, 1) for h >= 2 is bracketed using monotonicity of the geometric sum.
"""
from itertools import combinations_with_replacement
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Run without -O so that all checks execute.")

# h=0 forces x=1. At h=1 the root equation factors as (1-x)^2(1+x)=0.
tested = constants = 0
for h in range(2, 13):
    # For 0<x<1, the root equation is sum(x^j, 2 <= j <= h+1) = 1.
    lo, hi = F(0), F(1)
    for _ in range(48):
        x = (lo + hi) / 2
        if sum(x**j for j in range(2, h + 2)) < 1:
            lo = x
        else:
            hi = x
    assert sum(lo**j for j in range(2, h + 2)) < 1
    assert sum(hi**j for j in range(2, h + 2)) >= 1
    # Lower interval endpoint for the original projection polynomial.
    q = 2**48
    denom = q**(h+1)
    lpow = [int(denom * lo**j) for j in range(h+2)]
    upow = [int(denom * hi**j) for j in range(h+2)]
    for a in combinations_with_replacement(range(-2,3),h+2):
        tested += 1
        if a[0] == a[-1]:
            # Check polynomial coefficients in increasing order of degree.
            # (1-x) times the projection is a[0] times the root equation.
            projection = [a[h+1], a[h]-a[0]] + [-a[j] for j in range(1, h+1)]
            product = [b-c for b,c in zip(projection+[0], [0]+projection)]
            assert product == [a[0], -a[0], -a[0]] + [0]*(h-1) + [a[0]]
            constants += 1
            continue
        v = denom*a[h+1] + a[h]*(lpow[1] if a[h]>=0 else upow[1])
        v -= sum(a[j]*(upow[j+1] if a[j]>0 else lpow[j+1]) for j in range(h+1))
        assert v > 0, (a, v)
print(tested, 'histories', tested - constants, 'strictly positive', constants, 'constant')
