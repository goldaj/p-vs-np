import numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
ones=(1<<30)-1; Z=[ones^v for v in M]
A={0,1,5,6,13,23};AC={2,4,7,8,12,19,23,24,28};B={7,8,9,13}
cols=lambda t:{j for j in range(30) if t>>j&1}
BC=cols(Z[7]&Z[8]&Z[9]&Z[13]);assert AC&BC=={28}
inters={ones}
for z in Z:inters|={r&z for r in inters}
bad=[i for i in range(25) if M[i]>>28&1]
cells=[(i,j) for i in bad for j in cols(Z[i]) if not ((i in A and j in AC) or (i in B and j in BC))]
can=[]
for c in sorted(inters):
 if not c or (c>>28&1):continue
 rr={i for i in range(25) if not c&~Z[i]}
 area=len(rr)*c.bit_count()
 if 42<=area<=49:can.append((rr,cols(c),area))
print("intersections, m0 candidates, required full cover cells",len(inters),len(can),len(cells),flush=True)
rows=[];lb=[];ub=[]
def add(x,l,u=np.inf):rows.append(x);lb.append(l);ub.append(u)
N=len(can)
add(np.ones(N),10,10)
add([len(rr)==3 for rr,_,_ in can],1)
add([a==49 for _,_,a in can],1)
for i in range(25):
 add([i in rr for rr,_,_ in can], (3 if i in bad else 1)-int(i in A)-int(i in B))
for j in range(30):
 add([j in cc for _,cc,_ in can],(4 if j==28 else 3)-2-int(j in AC)-int(j in BC))
for i,j in cells:add([i in rr and j in cc for rr,cc,_ in can],1)
for s in range(477,490):
 use=np.array([572<=s+2*a for _,_,a in can])
 out=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(np.zeros(N),use*10),constraints=LinearConstraint(np.asarray([*rows,[a for _,_,a in can]],float),[*lb,s],[*ub,s]),
  options={"time_limit":3.0})
 print(s,out.status,out.message,flush=True)
 if out.x is not None and np.max(np.abs(np.rint(out.x)-out.x))<1e-6 and np.any(out.x>.1):
  print([[sorted(rr),sorted(cc),a,int(round(v))] for (rr,cc,a),v in zip(can,out.x) if v>.1],flush=True);break
