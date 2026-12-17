from itertools import product

tested = 0
for n in range(4):
    m = 1 << n
    for degree, block, p in product(range(n+1), range(m), range(1 << m)):
        support = [i for i in range(m) if (p >> i) & 1]
        if block.bit_count() <= degree and all(i & block == i for i in support):
            assert all(i.bit_count() <= degree for i in support)
            tested += 1
    if n:
        top = 1 << (m - 1)
        low = lambda p: all(not (p >> i) & 1 for i in range(m) if i.bit_count() == n)
        projection = lambda p: p & top
        assert all(projection(p) == 0 for p in range(1 << m) if low(p))
        assert not low(top) and projection(top) == top != 0
assert tested == 444
print(tested)
