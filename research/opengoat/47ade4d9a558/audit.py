import itertools

def actual(r):
    count=0
    for start in range(3):
        q=start
        for rung in r:
            if q==rung:
                break
            q=3-q-rung
        else:
            count+=q!=start
    return count

def expected(r):
    p=[k for k,x in enumerate(r) if x]
    if any(b!=a+1 for a,b in zip(p[::2],p[1::2])):
        return 0
    for i in range(1,len(p),2):
        a,b=p[i],p[(i+1)%len(p)]
        wrap=i==len(p)-1
        z=(len(r)-1-a+b) if wrap else (b-a-1)
        if (r[a]!=r[b])!=bool((z+wrap)%2):
            return 0
    return 1

totals=[0,0,0];feasible=[0,0,0]
for n in range(2,11):
    for r in itertools.product(range(3),repeat=n):
        z=r.count(0)
        if z>2 or n-z<2 or (n-z)%2:
            continue
        for mark in range(n):
            t=r[mark:]+r[:mark]
            a,b=actual(t),expected(t)
            assert a==b,(r,mark,a,b)
            totals[z]+=1
            feasible[z]+=a
assert totals==[12744,24308,131072] and feasible==[516,1016,3208]
print('By zero count:', totals, 'feasible', feasible)
