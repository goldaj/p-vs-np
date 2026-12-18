import json
import numpy as np
from scipy.optimize import linprog
M=np.array([34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022848,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688],dtype=np.uint32)
K=np.fromfile('boxes.bin',dtype='<u4').reshape(-1,2)
pairs=json.load(open('demand.json'))
D=np.array([x[1] for x in pairs],dtype=np.int16)
# 601 cells, each followed by their row position, then 30 column positions.
rs=[];cs=[]
for i in range(25):
 for j in range(30):
  if not int(M[i])>>j&1: rs.append(1<<i);cs.append(1<<j)
 rs.append(1<<i);cs.append(0)
for j in range(30):rs.append(0);cs.append(1<<j)
rs=np.array(rs,dtype=np.uint32);cs=np.array(cs,dtype=np.uint32)
B=np.empty((len(K),len(rs)),np.float32)
for a in range(0,len(K),4096):
 k=K[a:a+4096]
 B[a:a+len(k)]=((k[:,0:1]&rs)==rs)&((k[:,1:2]&cs)==cs)
assert B.shape==(362765,656) and D.shape==(969,656) and B.max(axis=0).min()==1
E=np.c_[-D,np.ones(len(D))]
rng=np.random.default_rng(20261218)
ix=np.union1d(B.argmax(axis=0),rng.choice(len(K),size=360,replace=False))
c=np.r_[np.zeros(B.shape[1]),-1]
for it in range(24):
 np.save("active_ix.npy",ix)
 u=np.vstack((np.c_[B[ix],np.zeros(len(ix))],E))
 fit=linprog(c,A_ub=u,b_ub=np.r_[np.ones(len(ix)),np.zeros(len(D))],bounds=(0,None),method="highs-ipm",options={"time_limit":18})
 if not fit.success:
  print(json.dumps({'iteration':it,'status':int(fit.status),'message':fit.message}),flush=True);break
 p=fit.x[:-1]; vals=B@p.astype(np.float32); f=float(fit.x[-1]); mx=float(vals.max())
 raw={'iteration':it,'constraints':len(ix),'objective_restricted':f,'max_competitor':mx,'candidate_ratio':f/mx}
 print(json.dumps(raw),flush=True)
 if f<=10+1e-8:
  marg=-fit.ineqlin.marginals
  np.savez('dual_numeric.npz',bi=ix,bet=marg[:len(ix)],alp=marg[len(ix):])
  break
 if f/mx>10+1e-7:
  p_i=np.rint(p*10**7).astype(np.int64)
  dp=D@p_i
  cert=int(dp.min())-10*max(int(np.asarray(B[a:a+4096],dtype=np.int64).__matmul__(p_i).max()) for a in range(0,len(B),4096))
  if cert>0:
   json.dump({'weights':p_i.tolist(),'minimum_demand':int(dp.min()),'gap':cert},open('PRICE.json','w'))
   break
 top=np.argpartition(vals,-256)[-256:]
 new=np.setdiff1d(top,ix)
 new=new[vals[new]>1.000002]
 if not len(new): break
 ix=np.union1d(ix,new)
