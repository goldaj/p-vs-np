import numpy as np, json, os, sys
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
M=np.array([34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688],dtype=np.int64)
full=(1<<30)-1
allow=full^M
A=[0,1,5,6,13,23];B=[1,5,10,19]
ac=int(np.bitwise_and.reduce(allow[A]));bc=int(np.bitwise_and.reduce(allow[B]))
assert ac==sum(1<<j for j in (2,4,7,8,12,19,23,24,28)) and sum(1<<i for i in B)==525346
fixed=np.array([(ac if i in A else 0)|(bc if i in B else 0) for i in range(25)])
resid=allow^fixed
ri,ci=np.where((resid[:,None]>>np.arange(30))&1)
pairs=list(zip(ri.tolist(),ci.tolist()))
cols={full}
for a in allow.tolist(): cols |= {c&a for c in cols}
cs=np.array(sorted(cols-{0,full}),dtype=np.int64)
rs=np.zeros_like(cs)
for i,a in enumerate(allow): rs|=((cs&a)==cs).astype(np.int64)<<i
assert np.all(rs!=0)
seed_cols=set(allow.tolist())|{1<<j for j in range(30)}
# Each singleton column is already closed in this affine table; check coverage.
sel=set(np.flatnonzero(np.isin(cs,list(seed_cols))).tolist())
assert len(sel)==55
counts=np.zeros(len(cs),dtype=np.int64)
for i in range(25):
 counts+=np.array([int(x).bit_count() for x in (cs&resid[i])*((rs>>i)&1)],dtype=np.int64)
assert min(counts)>=0
def Aselected(sel):
 ids=np.array(sorted(sel))
 row=((rs[ids,None]>>ri)&1)!=0
 col=((cs[ids,None]>>ci)&1)!=0
 return ids,csc_matrix((row&col).T.astype(np.float64))
def prices(W):
 Y=np.empty(len(cs),dtype=np.float64)
 for lo in range(0,len(cs),20000):
  hi=min(lo+20000,len(cs))
  col=((cs[lo:hi,None]>>np.arange(30))&1).astype(np.float64)
  row=((rs[lo:hi,None]>>np.arange(25))&1)
  Y[lo:hi]=np.sum((col@W.T)*row,axis=1)
 return Y
def exact_cost(W):
 Y=np.zeros(len(cs),dtype=np.int64)
 for i,j in pairs:
  a=int(W[i,j])
  if a: Y+=a*((rs>>i)&1)*((cs>>j)&1)
 return Y
print("candidates",len(cs),"residual",len(ri),"second_cols",bc.bit_count(),"max_support",counts.max(),flush=True)
simpleW=np.zeros((25,30),dtype=np.int64);simpleW[ri,ci]=1
best=(int(simpleW.sum()),int(counts.max()))
scale=100000
iters=int(sys.argv[1]) if len(sys.argv)>1 else 18
for it in range(iters):
 ids,mat=Aselected(sel)
 fit=linprog(np.ones(len(ids)),A_ub=-mat,b_ub=-np.ones(len(ri)),bounds=[(0,None)]*len(ids),method="highs",options={"time_limit":14.0})
 if not fit.success:
  print("LP stopped",fit.message,flush=True);break
 w=np.maximum(0,-fit.ineqlin.marginals)
 W=np.zeros((25,30)); W[ri,ci]=w
 scores=prices(W)
 # Certify a global rational dual after rounding. Integer repricing is periodic.
 lower=float(w.sum()/max(1,scores.max()))
 if it%3==0 or it+1==iters or scores.max()<=1.000001:
  Wi=np.floor(W*scale+1e-8).astype(np.int64)
  mx=max(1,int(exact_cost(Wi).max()))
  num=int(Wi.sum())
  if num*best[1]>best[0]*mx:
   best=(num,mx)
   with open("dual.json","w") as f: json.dump({"weights":Wi.tolist(),"max_box_price":mx,"weight_sum":num},f)
  print("exact",it,best,flush=True)
 print("iter",it,"restricted",round(fit.fun,6),"global approx",round(lower,6),"colmax",round(scores.max(),6),"n",len(sel),flush=True)
 sel.update(np.argpartition(scores,-220)[-220:].tolist())
 if scores.max()<=1.000001: break
 ids,mat=Aselected(sel)
 np.savez("columns.npz",r=rs[ids],c=cs[ids])
print("exact lower",best,flush=True)
