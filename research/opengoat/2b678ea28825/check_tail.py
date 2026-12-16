from itertools import combinations, product
from math import prod
T=list(product((-1,0,1),repeat=3))
C=[tuple(prod(z[j] for j in range(3) if m>>j&1) for m in range(8)) for z in T]
target=(0,)*7+(1,)
def rank(cols,off):
    A=[list(v) for v in zip(*(v[off:] for v in cols))]
    r=0
    for j in range(len(cols)):
        p=next((i for i in range(r,len(A)) if A[i][j]),None)
        if p is None:continue
        A[r],A[p]=A[p],A[r]
        pivot=A[r][j]
        for i in range(r+1,len(A)):
            v=A[i][j]
            if v:
                A[i][j:]=[pivot*u-v*w for u,w in zip(A[i][j:],A[r][j:])]
        r+=1
    return r
for n in range(1,5):
    num=[0,0]; good=[[],[]]; size=0
    for I in combinations(range(27),n):
        size+=1; cols=[C[i] for i in I]
        for off in (0,1):
            if rank(cols,off)==rank(cols+[target],off):
                num[off]+=1;good[off].append([T[i] for i in I])
    print(n,size,num,good)
    assert num==([0,2] if n==4 else [0,0])
    if n==4:
        assert all(len(set(prod(z) for z in group))==1 and all(abs(x)==1 for z in group for x in z) for group in good[1])
