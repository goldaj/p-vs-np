"""Check the integral expansion and the final two scalar alternatives.

These are two tests of local consequences, without an assumption that
the tested tuples extend to relations D and E.
"""
from collections import Counter
from itertools import product


def expansion(i, j, k):
    vectors = list(product(range(-1, 2), repeat=3))
    plane = [x for x in vectors if not x[k]]
    count = 0
    for p, x, u in product(vectors, plane, plane):
        m = x[i]*u[j] - x[j]*u[i]
        if not m*p[k]:
            continue
        for v in vectors:
            z = tuple(p[k]*v[t] - v[k]*p[t] for t in range(3))
            a, d = m*v[k], m*p[k]
            b = z[i]*u[j] - z[j]*u[i]
            c = x[i]*z[j] - x[j]*z[i]
            assert d and all(d*v[t] == a*p[t] + b*x[t] + c*u[t]
                             for t in range(3))
            count += 1
    return count


def split():
    nonzero = (-2, -1, 1, 2)
    counts = Counter()
    for l, gp, au, w, rq, t in product(nonzero, repeat=6):
        for al, kw in product(range(-2, 3), repeat=2):
            # Third coordinate of E(AL,KW).
            if al*kw:
                continue
            # Third coordinate of the two expanded mixed states.
            ag, rem1 = divmod(gp*(al-au), l)
            kr, rem2 = divmod(w*t + rq*kw, w)
            if rem1 or rem2 or ag*kr:
                continue
            first = al == au and kw == 0
            second = al == 0 and kw != 0 and kr == 0
            assert first != second
            counts[1 if first else 2] += 1
    assert counts[1] and counts[2]
    return counts


if __name__ == "__main__":
    print("basis expansions", expansion(0, 1, 2) + expansion(1, 2, 0))
    counts = split()
    print("first alternative", counts[1], "second alternative", counts[2])
