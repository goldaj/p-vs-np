from itertools import combinations
from pathlib import Path
import re
import sympy as s
from sympy.polys.domains import QQ
from sympy.polys.matrices import DomainMatrix
from collections import Counter
t,x,y,z=s.symbols('t x y z')
P=QQ.frac_field(t)
m={'0':0,'1':1,'2':t,'3':-t,'4':-1}
pt=(((0,2),(1,4),(3,5)),((0,3),(1,4),(2,5)))
edges=list(combinations(range(6),2))
def co(polys,deg):
    mon=[(a,b,deg-a-b) for a in range(deg+1) for b in range(deg-a+1)]
    return DomainMatrix.from_Matrix(s.Matrix([[s.Poly(f,x,y,z).coeff_monomial(tag) for tag in mon] for f in polys])).convert_to(P)
def eval_(w,d,pairs):
    A={sum(1<<j for j in ed):m[c] for ed,c in zip(edges,w)}
    f=[1]
    for mask in range(1,64):
        I=[i for i in range(6) if mask>>i&1]
        f.append(s.expand(sum((-1)**(j+1)*A[(1<<I[0])|(1<<I[j])]*f[mask^(1<<I[0])^(1<<I[j])] for j in range(1,len(I)))) if len(I)%2==0 else 0)
    def em(k,i):a,b=pairs[i]; return ((k&1)<<a)|((k>>1)<<b)
    i,j=[x for x in range(3) if x!=d]
    ar=s.Matrix([[f[em(q,d)|em(a,i)|em(b,j)] for a in range(4) for b in range(4)] for q in range(4)])
    B=DomainMatrix.from_Matrix(ar).convert_to(P).rref()[0].to_Matrix()
    B=[list(B.row(j)) for j in range(4) if any(B.row(j))]
    if len(B)!=3:return (-1,'rank')
    mtx=s.Matrix(4,4,[sum(k[j]*v for j,v in enumerate((x,y,z))) for k in zip(*B)])
    polys=[s.expand(mtx.extract(R,C).det()) for R in combinations(range(4),2) for C in combinations(range(4),2)]
    polys=list({f for f in polys if f!=0})
    mon=[x*x,x*y,x*z,y*y,y*z,z*z]
    polys=sorted(polys,key=str)
    for k in (x,y,z):
        dst=[s.Poly(k*k,x,y,z).coeff_monomial(v) for v in mon]
        Q=s.Matrix([[s.Poly(f,x,y,z).coeff_monomial(v) for f in polys] for v in mon])
        try:
            coeff,pars=Q.gauss_jordan_solve(s.Matrix(dst))
        except ValueError:
            continue
        coeff=[s.cancel(v.subs(dict.fromkeys(pars,0))) for v in coeff]
        assert s.cancel(sum(a*b for a,b in zip(coeff,polys))-k*k)==0
        den=[s.denom(s.cancel(v)) for row in B for v in row]+[s.denom(a) for a in coeff]
        if not any(t in d.free_symbols for d in den):
            return str(k),tuple(str(d) for d in den if d!=1), sum(a!=0 for a in coeff)
    return None

T=[line.split() for line in Path(__file__).with_name('templates.tsv').read_text().splitlines()]
assert len(T)==76
tot=Counter()
for i,w in T:
    triples=[eval_(w,d,pt[int(i)]) for d in range(3)]
    fail=any(a is not None for a in triples)
    assert fail
    assert all(c is None or c[2]==1 and all(v in ('2','4','8') for v in c[1]) for c in triples)
    tot[bool(fail)]+=1
    print(i,w,triples,fail)
print('totals',dict(tot))
