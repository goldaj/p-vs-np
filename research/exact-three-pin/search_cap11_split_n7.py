import json
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
n=7; k=4
C=[(m,p) for m in range(1<<n) if m.bit_count()==k for p in range(1,1<<n) if p&m==p]
A=np.array([[(x&m)==p for m,p in C] for x in range(1,1<<n)]+[[(m>>j)&1 for m,p in C] for j in range(n)]+[[1]*len(C)],dtype=float)
l=np.r_[np.ones((1<<n)-1),np.zeros(n),0];u=np.r_[np.full((1<<n)-1,np.inf),[11,11,10,9,11,11,11],18]
f=np.random.default_rng(20261216).uniform(0,1e-4,len(C))+1
lb=np.zeros(len(C)); lb[C.index((60,16))]=1
opt=milp(f,integrality=np.ones(len(C)),bounds=Bounds(lb,1),constraints=LinearConstraint(A,l,u),options={'time_limit':40})
out={'status':int(opt.status),'message':opt.message,'found':opt.x is not None}
if opt.x is not None:
    x=np.rint(opt.x)
    assert np.max(abs(opt.x-x))<1e-5 and (A@x>=l).all() and (A@x<=u).all()
    choose=[C[i] for i in np.flatnonzero(x)]
    assert all(any(v&m==p for m,p in choose)==(v!=0) for v in range(1<<n))
    out['cubes']=choose
    out['degree']=[int(z) for z in (A@x)[-8:-1]]
print(json.dumps(out))
