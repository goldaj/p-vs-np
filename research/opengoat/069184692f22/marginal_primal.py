"""One anchor, one profile, relaxed row-constant cover dual."""
import json,runpy
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
src=runpy.run_path(str(Path(__file__).with_name('census.py')))
m,cols=src['m'],src['cols']
ax=3247;ay=src['seed'][ax]
profile=[40,44,49,49]+[54]*2+[50]*7
types=sorted(set(profile))
cnt=np.array([profile.count(a) for a in types])
x=[]; y=[]; area=[]
for b in cols-{0}:
    cs=b.bit_count()
    if not any(a%cs==0 for a in types):continue
    a=sum(1<<i for i,r in enumerate(m) if (r&b)==b)
    ar=a.bit_count()*cs
    if ar in types:x.append(a);y.append(b);area.append(ar)
x=np.array(x);y=np.array(y);area=np.array(area)
ed=np.array([(((ax>>i)&1)*5) for i in range(25)])
rowmask=((x[:,None]>>np.arange(25))&1)
W=rowmask*np.array([int(v).bit_count() for v in y])[:,None]-(rowmask*(ed>0))*np.array([int(v&ay).bit_count() for v in y])[:,None]
colmask=((y[:,None]>>np.arange(30))&1)
ec=np.array([((ay>>i)&1)*8 for i in range(30)])
V=colmask*np.array([int(v).bit_count() for v in x])[:,None]-(colmask*(ec>0))*np.array([int(v&ax).bit_count() for v in x])[:,None]
W=np.c_[W,V]
demand=np.r_[24-ed,20-ec]
D=len(demand)
groups=[np.flatnonzero(area==ar) for ar in types]
seen=set();rows=[];history=[]
for it in range(120):
    result=linprog(np.r_[np.zeros(D),cnt],A_ub=np.asarray(rows) if rows else None,
      b_ub=np.zeros(len(rows)) if rows else None,A_eq=np.r_[demand,np.zeros(len(types))][None,:],b_eq=[1],bounds=(0,None),method='highs')
    assert result.success
    vv=result.x[:D];mu=result.x[D:];weights=W@vv
    adds=0; check=[]
    for j,g in enumerate(groups):
        k=g[np.argmax(weights[g])]
        check.append(weights[k])
        if weights[k]>mu[j]+1e-8 and k not in seen:
            row=np.r_[W[k],np.zeros(len(types))]
            row[D+j]=-1
            rows.append(row);seen.add(k);adds+=1
    upper=float(cnt@check)
    history.append([float(result.fun),upper])
    if not adds or upper<1-1e-5:break
scale=10**7
iv=np.rint(vv*scale).astype(np.int64)
ints=W@iv
exactL=int(demand@iv)
exactR=int(cnt@[int(ints[g].max()) for g in groups])
from fractions import Fraction
from math import lcm
columns=np.array(sorted(seen))
P=W[columns].T
Ar=np.array([[int(area[k]==a) for k in columns] for a in types])
p0=linprog(-np.ones(len(columns))*0,A_ub=-P,b_ub=-demand,A_eq=Ar,b_eq=cnt,bounds=(0,None),method='highs')
if p0.success:
    import sympy as sp
    supp=np.flatnonzero(p0.x>1e-8)
    tight=np.flatnonzero(np.abs(P@p0.x-demand)<1e-7)
    eq=np.vstack((Ar[:,supp],P[tight][:,supp]))
    target=np.r_[cnt,demand[tight]]
    sol,params=sp.Matrix(eq.tolist()).gauss_jordan_solve(sp.Matrix(target.tolist()))
    assert not len(params)
    K=lcm(*(int(q.q) for q in sol))
    vals=np.array([int(q*K) for q in sol],dtype=object)
    exact=np.all(vals>=0) and np.array_equal(Ar[:,supp]@vals,cnt.astype(object)*K) and np.all(P[:,supp]@vals>=demand.astype(object)*K)
    assert exact
    witness=[[int(x[columns[i]]),int(y[columns[i]]),int(v)] for i,v in zip(supp,vals)]
    j0=dict(primal_status="checked",anchor=[ax,ay],denominator=K,support=len(supp),witness=witness,min_slack=int(min(P[:,supp]@vals-demand.astype(object)*K)))
    (Path(__file__).parent/'marginal_witness.json').write_text(json.dumps(j0,indent=2)+'\n')
    print(json.dumps({k:v for k,v in j0.items() if k!='witness'}))
else: print(json.dumps(dict(primal_status=p0.message)))
print(json.dumps(dict(profile=profile,iterations=it+1,rows=len(rows),tail=history[-2:],exact_lhs=exactL,exact_rhs=exactR,exact_certificate=exactL>exactR)))
