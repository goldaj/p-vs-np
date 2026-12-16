from itertools import combinations, combinations_with_replacement, product
from collections import Counter

def counts(k, total):
    if k==1:
        yield (total,)
    else:
        for i in range(total+1):
            for tail in counts(k-1,total-i):
                yield (i,)+tail

profiles=[]
for e in counts(7,9):
    signed=lambda power:sum((-1)**w*e[w-1]*(1 if power==0 else w if power==1 else w*(w-1)) for w in range(1,8))
    if tuple(signed(p) for p in (0,1,2))==(1,0,0):
        profiles.append(e)
assert profiles==[(0,3,1,0,3,2,0),(0,4,3,0,1,1,0)]

features=[(i,) for i in range(7)]+list(combinations(range(7),2))
atoms={w:[tuple(int(set(S)<=set(A)) for S in features) for A in combinations(range(7),w)] for w in (2,3,5,6)}
def profiles_for(w,n):
    return [tuple(map(sum,zip(*Q))) for Q in combinations_with_replacement(atoms[w],n)]
def combined(w,n,v,m):
    left,right=profiles_for(w,n),profiles_for(v,m)
    return Counter(tuple(a+b for a,b in zip(A,B)) for A,B in product(left,right))
expected=[(49588,61985),(74382,163170)]
for e,target in zip(profiles,expected):
    a=combined(2,e[1],6,e[5])
    b=combined(3,e[2],5,e[4])
    assert (sum(a.values()),sum(b.values()))==target
    assert not (a.keys() & b.keys())
    print(e,target,'no matching moment signatures')
