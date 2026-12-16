"""Check both orientations of local gate transitions and replay one bad KW+ trace."""
from itertools import product

case_count = 0
for op in (all, any):
    for x, y, s in product(product((0, 1), repeat=2), product((0, 1), repeat=2), (0, 1)):
        if (op(x), op(y)) != (s, 1-s):
            continue
        if op is all:
            choice = y if s else x
            legal = [j for j in range(2) if not choice[j]]
        else:
            choice = x if s else y
            legal = [j for j in range(2) if choice[j]]
        assert legal and all((x[j], y[j]) == (s, 1-s) for j in legal)
        case_count += 1

for s in (0, 1):
    child = (1-s, s)
    assert tuple(1-v for v in child) == (s, 1-s)

f = lambda z: (z[0] and not z[1]) or (z[0] and z[1])
for z in product((0, 1), repeat=2):
    assert f(z) == z[0]

x, y = (1, 0), (0, 1)
assert (f(x), f(y)) == (1, 0)
assert (x[0] and not x[1], y[0] and not y[1]) == (1, 0)
assert (1-x[1], 1-y[1]) == (1, 0)
assert (x[1], y[1]) == (0, 1)
assert {i for i in range(2) if x[i] > y[i]} == {0}
print(f"{case_count} binary-gate separating cases and both NOT orientations checked")
