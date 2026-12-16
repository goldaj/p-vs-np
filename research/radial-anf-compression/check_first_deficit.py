from itertools import combinations
from functools import reduce
from operator import xor
for h,expected in [(1,140),(2,30)]:
    m=2**(h+1)
    cov=[j for j in range(16) if j.bit_count()<=h]
    rows=[sum((x&k==k)<<j for j,k in enumerate(cov)) for x in range(16)]
    def annihilates(s):
        return reduce(xor,(rows[x] for x in s),0)==0
    assert not any(annihilates(s) for w in range(1,m) for s in combinations(range(16),w))
    count=0
    for s in combinations(range(16),m):
        u={x^s[0] for x in s}
        affine=all(x^y in u for x in u for y in u)
        assert annihilates(s)==affine
        count+=affine
    assert count==expected
    print(h,m,count)