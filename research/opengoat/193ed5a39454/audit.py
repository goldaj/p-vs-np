from fractions import Fraction
from math import ceil,floor
from random import Random

def interval(y,g,h,lo,hi):
    a0,a1,*A=range(3); B=range(3,5); C=range(5,7)
    def val(terms,x):
        return sum(k*x[i] for i,k in terms)
    tests=[([(a1,1),(a0,-1)],0)]
    tests += [([(i,1),(a0,-1)],h) for i in A]
    tests += [([(i,1),(j,-1)],2*h) for D in (B,C) for i in D for j in D if i<j]
    tests += [([(a0,1),(i,1),(j,1)],2*h) for i in B for j in C]
    for terms,H in tests:
        a,b=val(terms,y),val(terms,g)
        if b==0:
            if abs(a)>H:return []
        else:
            x,z=sorted((Fraction(-H-a,b),Fraction(H-a,b)))
            lo=max(lo,ceil(x));hi=min(hi,floor(z))
    return list(range(lo,hi+1))

def recover(y,g,h,t):
    w=[a+t*b for a,b in zip(y,g)]
    loB,hiB=-h-min(w[3:5]),h-max(w[3:5])
    loC,hiC=-h-min(w[5:7]),h-max(w[5:7])
    beta=max(loB,w[0]-hiC); gamma=w[0]-beta
    assert beta<=hiB and loC<=gamma<=hiC
    return (-w[0],beta,gamma)

def check(y,g,h,t,alpha,beta,gamma):
    if alpha+beta+gamma:return False
    z=[a+t*b+shift for a,b,shift in zip(y,g,[alpha]*3+[beta]*2+[gamma]*2)]
    return z[:2]==[0,0] and max(map(abs,z))<=h

rng=Random(20261216);tested=sol=0
for j in range(4096):
    y=[rng.randint(-5,5) for _ in range(7)];g=[rng.randint(-3,3) for _ in range(7)]
    h=rng.randint(0,8); bound=8
    brute=[]
    for t in range(-bound,bound+1):
        alpha=-y[0]-t*g[0]
        if any(check(y,g,h,t,alpha,beta,-alpha-beta) for beta in range(-h-y[3]-t*g[3],h-y[3]-t*g[3]+1)):
            brute.append(t)
    got=interval(y,g,h,-bound,bound)
    assert got==brute
    assert all(check(y,g,h,t,*recover(y,g,h,t)) for t in got)
    tested+=1;sol+=len(got)
print(tested,'fixtures;',sol,'feasible scalars in the artificial test window')
