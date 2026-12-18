import numpy as np, json,sys
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from fractions import Fraction
M=np.array([34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688],dtype=np.int64)
ALL=(1<<30)-1;allow=ALL^M
AR=sum(1<<i for i in [0,1,5,6,13,23]);BR=sum(1<<i for i in [1,5,6,10]);UR=1044;VR=792320;x=10
def last(r):return int(np.bitwise_and.reduce([allow[i] for i in range(25) if r>>i&1]))
def rows(c):return sum(1<<i for i,a in enumerate(allow) if c&a==c)
f=np.zeros(25,dtype=np.int64)
for r in [AR,BR,UR,VR]:
 c=last(r);assert rows(c)==r
 for i in range(25):
  if r>>i&1:f[i]|=c
resid=allow^f
ri,ci=np.where((resid[:,None]>>np.arange(30))&1)
assert len(ri)==432 and resid[x]==0
S={ALL}
for a in allow.tolist(): S|={c&a for c in S}
cs=np.array(sorted(S-{0,ALL}),dtype=np.int64)
rs=np.zeros_like(cs)
for i,a in enumerate(allow):rs|=((cs&a)==cs).astype(np.int64)<<i
keep=((rs>>x)&1)==0
rs,cs=rs[keep],cs[keep]
G=[np.flatnonzero((((rs>>i)&1)*((cs>>j)&1))) for i,j in [(11,7),(12,12),(14,24),(17,27),(20,9)]]+[np.arange(len(rs))]
print("candidate counts",len(rs),list(map(len,G)),flush=True)
rowsBits=((rs[:,None]>>np.arange(25))&1).astype(np.bool_)
columnsBits=((cs[:,None]>>np.arange(30))&1).astype(np.float32)
mult=[1,1,1,1,1,5]
cuts=set()
def hit(i):return (rowsBits[i,ri] & (columnsBits[i,ci]!=0))
def reconstruct(cut,lp):
 F=Fraction
 l=[[] for _ in range(6)]
 for (g,i),v in zip(cut,-lp.ineqlin.marginals):
  if v>1e-10:l[g].append((i,F(float(v)).limit_denominator(10**7)))
 coverage=[F(0)]*len(ri)
 for g,L in enumerate(l):
  z=sum((v for _,v in L),F(0))
  if z>mult[g]:return False
  for i,v in L:
   if v<0:return False
   for j in np.flatnonzero(hit(i)):coverage[j]+=v
 if min(coverage)<1:return False
 cert={"families":[[{"row_mask":int(rs[i]),"column_mask":int(cs[i]),"weight":str(v)} for i,v in L] for L in l],"minimum_coverage":str(min(coverage))}
 with open("fractional.json","w") as f:json.dump(cert,f,indent=2)
 return True
def price(w):
 W=np.zeros((25,30),dtype=np.float32);W[ri,ci]=w.astype(np.float32)
 y=np.zeros(len(rs),dtype=np.float32)
 for lo in range(0,len(rs),20000):
  hi=min(lo+20000,len(rs))
  y[lo:hi]=np.sum((columnsBits[lo:hi]@W.T)*rowsBits[lo:hi],axis=1)
 return y
def exact_binary(w):
 # float32 pricing is exact for integer mask weights / these dimensions.
 y=price(w.astype(float))
 assert np.all(y==np.rint(y))
 bounds=[int(y[I].max()) for I in G]
 deficit=int(w.sum())-sum(a*b for a,b in zip(bounds,mult))
 return deficit,bounds
for g,I in enumerate(G):
 for k in np.linspace(0,len(I)-1,12,dtype=int):cuts.add((g,int(I[k])))
best=0
for it in range(40):
 keys=sorted(cuts);A=lil_matrix((len(cuts),len(ri)+6))
 for k,(g,i) in enumerate(keys):
  j=np.flatnonzero(hit(i))
  A.rows[k]=j.tolist()+[len(ri)+g]
  A.data[k]=[1.]*(len(j))+[-1.]
 fit=linprog(np.r_[-np.ones(len(ri)),mult],A_ub=A.tocsr(),b_ub=np.zeros(len(keys)),
       bounds=[(0,1)]*len(ri)+[(0,None)]*6,method="highs",options={"time_limit":12.})
 if not fit.success:print("stopped",fit.message,flush=True);break
 w=fit.x[:len(ri)];y=price(w)
 np.savez("relax.npz",keys=np.array(keys),w=w,upper=-fit.fun)
 print("weight bins",np.unique(np.rint(w*10).astype(int),return_counts=True)[1].tolist(),flush=True)
 maxpred=[float(y[I].max()) for I in G]
 lb=float(w.sum()-sum(a*b for a,b in zip(maxpred,mult)))
 print(it,"upper",round(-fit.fun,7),"relaxed lower",round(lb,7),"cuts",len(cuts),flush=True)
 if -fit.fun<1e-8:
  ok=reconstruct(keys,fit)
  print("fractional exact",ok,flush=True)
  if ok:break
 if it%3==0 or lb>0:
  for th in [0.01,.10,.20,.30,.40,.50,.60,.70,.80,.90,.99]:
   m=w>=th
   z,B=exact_binary(m)
   if z>best:
    best=z
    with open("positive.json","w") as f:json.dump({"cells":[[int(ri[k]),int(ci[k])] for k in np.flatnonzero(m)],"bounds":B,"gap":z},f,indent=2)
    print("positive verified maxima",best,B,flush=True)
 if best>0:break
 old=len(cuts)
 for g,I in enumerate(G):
  vals=y[I]
  top=min(64,len(vals));J=np.argpartition(vals,-top)[-top:]
  for j in J:
   if vals[j]>fit.x[len(ri)+g]+5e-5: cuts.add((g,int(I[j])))
 if len(cuts)==old:break
np.savez("relax.npz",keys=np.array(keys),w=w,upper=-fit.fun)

