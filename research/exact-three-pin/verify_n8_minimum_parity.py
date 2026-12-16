import json
from itertools import combinations
from pathlib import Path

n=8; k=4
def span(rows):
    a=[0]
    for v in rows:a += [v^u for u in a]
    return bytes(sorted(a))
def subspaces():
    for piv in combinations(range(n),k):
        cells=[(i,j) for i in range(k) for j in range(piv[i]+1,n) if j not in piv]
        for x in range(1<<len(cells)):
            rows=[1<<p for p in piv]
            for z,(i,j) in enumerate(cells):
                if x>>z&1: rows[i]^=1<<j
            yield span(rows)
def adjacent(i):
    return bytes(x^(3<<i) if ((x>>i)^(x>>(i+1)))&1 else x for x in range(256))
P=[adjacent(i) for i in range(n-1)]
H=[x for x in range(256) if x.bit_count()>4]
def compatible(B):
    K=[u for u in B if u in H]
    if not K:return False
    return any(all((u&z).bit_count()%2==1 for u in K) for z in range(256))
def verify(B,z):
    assert len(z)==len(H)+1 and all(type(u) is int for u in z)
    assert sum(c*(-7 if h in B else 1) for h,c in zip(H,z))+9*z[-1]<0
    assert min(sum(c*(-1 if (h&x).bit_count()%2 else 1) for h,c in zip(H,z))+z[-1] for x in range(1,256))>=0
D=json.loads((Path(__file__).parent/'n8_minimum_parity_duals.json').read_text())
C={bytes(x['B']):x['dual_signed'] for x in D}
assert len(C)==64
U=set(subspaces())
assert len(U)==200787
visited=set(); checked=set(); orbits=valid=reject=count_valid=0
for s in U:
    if s in visited:continue
    orbits+=1; q=[s]; visited.add(s)
    for u in q:
        for t in P:
            v=bytes(sorted(u.translate(t)))
            if v not in visited:
                assert v in U
                visited.add(v);q.append(v)
    cert=[v for v in q if v in C]
    if compatible(s):
        valid+=1;count_valid+=len(q)
        assert len(cert)==1 and compatible(cert[0])
        b=cert[0];verify(set(b),C[b]);checked.add(b)
    else:
        reject+=len(q);assert not cert
assert visited==U and checked==set(C) and (orbits,valid,reject,count_valid)==(106,64,98511,102276)
print('Verified 64 exact dual certificates in 106 orbits over 200787 subspaces')
