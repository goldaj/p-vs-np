"""No dependencies. Exact-cover geometry control; each row is a graph vertex."""
from itertools import product,combinations

def graph(r):
    s=0;edges=[];parts=[]
    for m in [6*r]+[3]*r:
        left=tuple(range(s,s+m)); right=tuple(range(s+m,s+2*m))
        edges.extend((left[i],right[(i+j)%m]) for i in range(m) for j in (0,1,2))
        parts.append((left,right));s+=2*m
    return edges,parts

def defect(E,X):
    return sum((u in X)==(v in X) for u,v in E)

def test(r):
    E,P=graph(r);n=18*r
    assert len(set(E))==27*r
    covers=[set().union(*C) for C in product(*P)] if r<=10 else None
    if covers:
        assert all(len(S)==n//2 and defect(E,S)==0 for S in covers)
        assert sorted({len(A^B) for A in covers[:1] for B in covers}) == [6*i + k for k in (0,12*r) for i in range(r+1)]
    if r==1:
        actual={frozenset(c) for c in combinations(range(n), n//2) if defect(E,c)==0}
        assert actual==set(map(frozenset,covers))
    S=set().union(*(L for L,R in P)); peak=0; halfway=None
    for j,(u,v) in enumerate(zip(*P[0]),1):
        for x in (u,v):
            S.symmetric_difference_update([x]);peak=max(peak,defect(E,S))
        if j==3*r: halfway=defect(E,S)
    assert halfway==6 and peak<=9 and defect(E,S)==0
    return peak

if __name__=="__main__":
    peaks={test(r) for r in range(1,31)}
    print("r=1..30: maximum observed defects on the proposed paths",sorted(peaks))
    print("r=1: all 48620 candidate covers checked; r=1..10 exact distance support from component choices")
