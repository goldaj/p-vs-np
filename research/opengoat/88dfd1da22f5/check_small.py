from itertools import product, combinations

def det(M):
    if not M: return 1
    return sum((-1)**i * a * det([row[:i]+row[i+1:] for row in M[1:]])
               for i,a in enumerate(M[0]) if a)

def test(a,b,c):
    n=a+b+c
    ed=list(product(range(a),range(a,a+b),range(a+b,n)))
    checked=both=isolated=0
    for triples in combinations(ed,n-3):
        if any(len({(v[i],v[j]) for v in triples}) < n-3
               for i,j in [(0,1),(0,2),(1,2)]): continue
        cs=[{i} for i in range(a,n)]
        for _,u,v in triples:
            X=next(x for x in cs if u in x)
            Y=next(y for y in cs if v in y)
            if X is not Y:
                cs.remove(X); cs.remove(Y); cs.append(X|Y)
        if len(cs)<2: continue
        def minor(anchors):
            return det([[int(i in row) for i in range(n) if i not in anchors]
                        for row in triples])
        from math import gcd
        g=gcd(*(minor(h) for h in combinations(range(n),3)))
        if not g: continue
        checked+=1
        assert len(cs)==2
        assert all(abs(minor(h))==g for h in product(range(a),*cs))
        if g!=1: continue
        both+=1
        isolated+=int(any(len(x)==1 for x in cs))
        assert all(abs(minor(h))==1 for h in product(range(a),*cs))
    return checked,both,isolated

for sizes in [(1,2,1),(1,2,2),(2,2,2),(2,2,3),(3,2,3),(3,3,3)]:
    print(sizes,test(*sizes))
