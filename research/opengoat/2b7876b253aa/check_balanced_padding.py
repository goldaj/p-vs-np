"""Check balanced KRW padding on all nonconstant monotone functions of up to 3 bits."""
from itertools import product

def directions(x, y, a, b):
    if a > b:
        return {j for j, (u, v) in enumerate(zip(x, y)) if u > v}
    if a < b:
        return {j for j, (u, v) in enumerate(zip(x, y)) if u < v}
    return {j for j, (u, v) in enumerate(zip(x, y)) if u != v}

def E(x, a):
    return x + tuple(1-u for u in x) + (a, 1-a)

tested = 0
for n in range(1, 4):
    V = list(product((0, 1), repeat=n))
    le = [(i, j) for i, x in enumerate(V) for j, y in enumerate(V)
          if all(u <= v for u, v in zip(x, y))]
    for values in product((0, 1), repeat=len(V)):
        if values[0] == values[-1] or any(values[i] > values[j] for i, j in le):
            continue
        assert len({E(x, a) for x, a in zip(V, values)}) == len(V)
        assert all(sum(E(x, a)) == n+1 for x, a in zip(V, values))
        for (x, a), (y, b) in product(zip(V, values), repeat=2):
            if a != b:
                assert 2*n in directions(E(x, a), E(y, b), a, b)
                tested += 1

x0, x1, y = (1, 0), (0, 1), (0, 0)
assert directions(x0, y, 1, 0) == {0}
assert directions(x1, y, 1, 0) == {1}
assert 4 in directions(E(x0, 1), E(y, 0), 1, 0)
assert 4 in directions(E(x1, 1), E(y, 0), 1, 0)
print(f"{tested} unequal-label ordered pairs; padding obstruction checked")
