"""Two exact nonvacuity examples and a check of the order of the tensor factors."""
from itertools import product

I = range(3)
E = tuple(tuple(int(i == j) for j in I) for i in I)
U = (1, 1, 1)


def act(a, v):
    return tuple(sum(a[i][j] * v[j] for j in I) for i in I)


def run(a, w):
    v = U
    for letter in w:
        v = act(a[letter], v)
    return v


def tensor(v, w):
    return tuple(tuple(i * j for j in w) for i in v)


def update(a, b, t):
    return tuple(tuple(sum(a[i][k] * b[j][l] * t[k][l] for k, l in product(I, repeat=2))
                       for j in I) for i in I)


def check(a, b):
    count = 0
    for n in range(6):
        for w in product(I, repeat=n):
            x, y = run(a, w), run(b, w)
            for c in I:
                # The c-th test matrix is the projection onto coordinate c.
                assert (x[c] * y[c] != 0) == all(e == c for e in w)
                count += 1
    return count


def main():
    projections = tuple(tensor(e, e) for e in E)
    fixed = (E, E, E)
    total = check(projections, fixed) + check(fixed, projections)
    assert total == 2184
    assert act(projections[2], E[0]) == (0, 0, 0)
    assert all(act(E, e) == e for e in E)
    # Nonsymmetric matrices catch accidental transposition of either factor.
    a = ((2, 1, -3), (0, 1, 2), (1, 0, -1))
    b = ((0, 0, 1), (2, -2, 4), (1, -1, 3))
    checked = 0
    for v in product((-1, 0, 1), repeat=3):
        for w in product((-1, 0, 1), repeat=3):
            assert update(a, b, tensor(v, w)) == tensor(act(a, v), act(b, w))
            checked += 1
    assert checked == 729
    print(f"{total} word/colour checks, {checked} tensor identities")


if __name__ == "__main__":
    main()
