"""Enumerate closed AG(2,5) rectangles and AGL orbits of size 8 by 5."""
from collections import Counter
from itertools import combinations_with_replacement, product
Q=5
F=(1<<30)-1
forbidden=[sum(1<<(5*d+(y-d*x)%5) for d in range(Q))+(1<<(25+x))
           for x,y in product(range(Q),repeat=2)]
assert forbidden[:5] == [34636833,35719234,37884036,42213640,50872848]
assert forbidden[-1] == 545392688
m=[F^v for v in forbidden]
cols={F}
for r in m:
    cols.update(r&y for y in list(cols))
size=Counter()
seed={}
for y in cols-{0}:
    x=sum(1<<i for i,r in enumerate(m) if (r&y)==y)
    if x:
        a,b = x.bit_count(),y.bit_count()
        size[a*b]+=1
        if (a,b)==(8,5):
            seed[x]=y
print('nonempty',sum(size.values()),'histogram',sorted(size.items()))
seen=set()
G=[(a,b,c,d,e,g) for a,b,c,d,e,g in product(range(Q),repeat=6) if (a*d-b*c)%Q]
assert len(G)==12000
for x in sorted(seed):
    if x in seen:
        continue
    pts=[divmod(i,Q) for i in range(25) if (x>>i)&1]
    orbit={sum(1<<(Q*((a*r+b*y+e)%Q)+(c*r+d*y+g)%Q) for r,y in pts)
           for a,b,c,d,e,g in G}
    assert not (orbit&seen) and orbit.issubset(seed)
    seen |= orbit
    print('orbit',x,seed[x],len(orbit),len(G)//len(orbit))
assert seen==set(seed)
areas=[a for a in sorted(size) if 40<=a<50]
print('residual profiles',[v for v in combinations_with_replacement(areas,4) if sum(v)==182])
