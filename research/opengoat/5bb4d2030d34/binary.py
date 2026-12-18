from pathlib import Path
src=Path("solve2.py").read_text().split("for g,I in enumerate(G):")[0]
exec(src)
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import vstack, csc_matrix
with np.load("relax.npz") as z:
 cuts=set(map(tuple,z["keys"]))
def constraints(cuts):
 keys=sorted(cuts);A=lil_matrix((len(cuts),len(ri)+6))
 for k,(g,i) in enumerate(keys):
  j=np.flatnonzero(hit(i)); A.rows[k]=j.tolist()+[len(ri)+g];A.data[k]=[1.]*(len(j))+[-1.]
 return keys,A.tocsc()
coef=np.r_[-np.ones(len(ri)),mult]
keys,A=constraints(cuts)
fit=linprog(coef,A_ub=A,b_ub=np.zeros(len(keys)),bounds=[(0,1)]*len(ri)+[(0,None)]*6,method="highs")
assert fit.success
D=10**7
cert=[]
coverage=np.zeros(len(ri),dtype=np.int64); group=np.zeros(6,dtype=np.int64)
for (g,i),v in zip(keys,-fit.ineqlin.marginals):
 a=int(np.floor(max(0.,v)*D))
 if not a:continue
 cert.append(dict(group=int(g),r=int(rs[i]),c=int(cs[i]),numerator=a))
 group[g]+=a;coverage[hit(i)]+=a
assert np.all(group<=D*np.array(mult))
upper=int(np.maximum(0,D-coverage).sum())
assert upper<4*D
with open("upper.json","w") as f:json.dump(dict(D=D,numerator=upper,weights=cert),f,indent=2)
print("exact rational upper",upper,D,"coefficients",len(cert),flush=True)
rng=np.random.default_rng(20261218)
for it in range(5):
 keys,A=constraints(cuts)
 AA=vstack([A,csc_matrix(coef.reshape(1,-1))],format="csc")
 ub=np.ones(len(ri)+6); ub[-6:]=54
 sol=milp(coef,integrality=np.r_[np.ones(len(ri)),np.zeros(6)], bounds=Bounds(0,ub),
      constraints=LinearConstraint(AA,np.full(len(keys)+1,-np.inf),np.r_[np.zeros(len(keys)),-1]),
      options={"time_limit":16.,"mip_rel_gap":0.0})
 print(it,sol.message,"bound",getattr(sol,"mip_dual_bound",None),flush=True)
 if sol.x is None:break
 W=sol.x[:len(ri)]>.5
 gap,H=exact_binary(W)
 print("exact witness test",int(W.sum()),gap,H,flush=True)
 if gap>0:
  with open("positive.json","w") as f:json.dump(dict(cells=[[int(ri[k]),int(ci[k])] for k in np.flatnonzero(W)],bounds=H,gap=gap),f,indent=2)
  break
 y=price(W)
 old=len(cuts)
 for g,I in enumerate(G):
  vals=y[I]
  top=min(160,len(vals));J=np.argpartition(vals,-top)[-top:]
  for j in J:
   if vals[j]>sol.x[len(ri)+g]+1e-6: cuts.add((g,int(I[j])))
 if len(cuts)==old:break
