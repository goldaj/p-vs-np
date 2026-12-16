from fractions import Fraction as Q

def lift(a,b,c,last=None):
    m=len(a)
    w=[Q(0)]*(m+1)
    if last is None:
        for i in range(m):
            w[i+1]=2*w[i]+c[i]-a[i]-b[i]
    else:
        w[-1]=last
        for i in reversed(range(m)):
            w[i]=(w[i+1]+a[i]+b[i]-c[i])/2
    u=[a[i]-w[i] for i in range(m)]
    v=[b[i]-w[i] for i in range(m)]
    assert [u[i]+w[i] for i in range(m)]==a
    assert [v[i]+w[i] for i in range(m)]==b
    assert [u[i]+v[i]+w[i+1] for i in range(m)]==c
    return max(map(abs,u+v+w))

count=0
for m in range(1,13):
    for j in range(m):
        q=2**(m-j-1)
        for block in range(3):
            y=[[Q(0)]*m for _ in range(3)]
            y[block][j]=Q(1)
            real=Q(q,2*q+1) if block==2 else Q(1,2)
            assert lift(*y,last=real if block==2 else Q(0))==real
            assert lift(*y)==q
            count+=1
print(count,'unit targets checked with exact rational arithmetic')
