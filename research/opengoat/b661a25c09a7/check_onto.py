"""Exact integer checks for the uniform onto-string calculation. Python 3.10+."""
from fractions import Fraction as Q
from math import comb, factorial
from functools import lru_cache


@lru_cache(None)
def onto(m, k):
    """Inclusion-exclusion, independent of the two deletion bounds."""
    assert m >= 0 and k >= 0
    return sum((-1)**(k-i) * comb(k, i) * i**m for i in range(k+1))


def bin_counts():
    pairs = 0
    for m in range(101):
        for k in range(m+3):
            f, g = onto(m, k), onto(m+1, k)
            assert k*f <= g
            assert max(0, m+1-k)*g <= (m+1)*k*f
            pairs += 1
    print("Consecutive count pairs", pairs)


def supply_laws():
    tests = 0
    for k in range(2, 14):
        for m in range(k, 8*k+1):
            for h in range(1, k):
                p = [comb(m, z)*onto(z, h)*onto(m-z, k-h)
                     for z in range(m+1)]
                assert sum(p) == onto(m, k)
                for z in range(h, m):
                    assert (z+1-h)*(k-h)*p[z+1] <= m*h*p[z]
                tests += 1
    print("Supply distributions", tests)


def marks():
    tests = 0
    for u in range(1, 21):
        for m in range(u+1, 9*u+1):
            x = onto(m-1, u)
            total = onto(m, u+1)
            assert total == sum(comb(m, i)*onto(m-i, u)
                                for i in range(1, m-u+1))
            if m-u >= 6:
                q = Q(m-u-5, u)
                for i in range(1, 7):
                    assert comb(m, i)*onto(m-i, u)*factorial(i) >= m*x*q**(i-1)
            for a in range(min(m, u-1, 8)+1):
                good = sum(comb(a, i)*onto(m-i, u) for i in range(1, a+1))
                if a:
                    assert good*u**(a-1) <= x*a*(u+1)**(a-1)
                else:
                    assert good == 0
                tests += 1
    print("Marked-bin tests", tests)


def constants():
    # For 0 <= x < 82, the series through degree 80 and a geometric tail.
    def bounds(x):
        assert 0 <= x < 82
        low = sum(x**i/Q(factorial(i)) for i in range(81))
        return low, low + x**81/Q(factorial(81))/(1-x/Q(82))
    lo = lambda x: bounds(x)[0]
    hi = lambda x: bounds(x)[1]
    # Large core and enough triples. Both failure exponents exceed .01.
    assert lo(5) > 100 and Q(15, 2)*Q(98, 100)**2 > Q(13, 2)
    assert lo(4) > 50 and Q(3, 10)*hi(Q(28, 25)) < 1
    assert 8*Q(195, 100) >= 15
    assert Q(1, 10)+8*Q(1, 9) < 1
    assert sum(Q(49, 10)**(j-1)/factorial(j) for j in range(1, 7)) > 20
    assert 2*Q(39, 37)/(Q(1185, 100)*20) <= Q(1, 100)
    assert hi(Q(8, 5)) < 5
    assert Q(2, 10)-Q(9, 10)*Q(3, 5) < -Q(1, 4)
    assert 4*hi(1)*10000 < lo(12)
    assert hi(9) < 10000 and 90*hi(1) < lo(6)
    print("Rational constant bounds passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    bin_counts()
    supply_laws()
    marks()
    constants()
