from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product, permutations
from math import comb, prod
F=(-1,0,1)
heads=list(product(F,repeat=4))
tails=list(product(F,repeat=3))
P=list(permutations(range(4)))
classes=defaultdict(set)
for h,t in product(heads,tails):
    classes[(h.count(-1),h.count(1),t)].add(h)
tests=0; costs=Counter()
for (a,b,t),O in classes.items():
    C=comb(4,a)*comb(4-a,b)
    costs[C]+=1
    assert len(O)==C
    h=next(iter(O))
    assert O=={tuple(h[j] for j in p) for p in P}
    m=[]
    for j in range(5):
        coefficient=sum((-1)**i*comb(a,i)*comb(b,j-i)
                        for i in range(j+1))
        m.append(Fraction(coefficient,comb(4,j)))
    for J in range(16):
        for K in range(8):
            A=sum(prod(h[i] for i in range(4) if J>>i&1)*
                  prod(t[i] for i in range(3) if K>>i&1) for h in O)
            B=C*m[J.bit_count()]*prod(t[i] for i in range(3) if K>>i&1)
            assert A==B
            tests+=1
    if C==1:assert m[3]==m[1] and m[4]==m[2]
assert sum(c*n for c,n in costs.items())==3**7
print(len(classes),dict(sorted(costs.items())),tests)
