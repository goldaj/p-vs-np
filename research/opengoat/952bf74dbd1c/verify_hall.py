"""Reprice the complete closed-box catalogue using integer weights (requires NumPy)."""
import json,sys,numpy as np
from pathlib import Path
p=Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('fixed_opening_dual.json'))
c=json.loads(p.read_bytes())
M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
F=(1<<30)-1
Z=[F^m for m in M]
mask=lambda xs:sum(1<<i for i in xs)
def box(I):
 R=mask(I); C=F
 for i in I:C &= Z[i]
 return R,C
A=[box(I) for I in [(0,1,5,6,13,23),(3,5,10,19),(5,9,15,16,21)]]
opened=tuple(c['fixed_opening'])
oc,cc=opened
assert oc.bit_count()==7 and oc&(1<<2) and cc&(1<<18) and not oc&(1<<5)
assert box([i for i in range(25) if oc>>i&1])==opened
assert mask(i for i,z in enumerate(Z) if (z&cc)==cc)==oc
A.append(opened)
q={(axis,i):max(0,3-sum((v[axis]>>i)&1 for v in A)) for axis,n in enumerate((25,30)) for i in range(n)}
sets={F}
for z in Z: sets|={c&z for c in sets}
candidates=[]
for s in sets:
 if not s: continue
 r=mask(i for i,z in enumerate(Z) if (z&s)==s)
 if r and not(r>>5&1):candidates.append((r,s))
assert len(candidates)==262930
R,C=np.asarray(candidates,dtype=np.int64).T
S=np.zeros(len(R),dtype=np.int64)
demand=0
seen=set()
assert sum(t[3] for t in c['prices']) < 2**50
for kind,i,j,w in c['prices']:
 assert w>0 and (kind,i,j) not in seen
 seen.add((kind,i,j))
 if kind=='e':
  assert 0<=i<25 and 0<=j<30 and ((Z[i]>>j)&1)
  assert all(not ((r>>i&1) and (b>>j&1)) for r,b in A)
  demand+=w; S+=w*(((R>>i)&(C>>j))&1)
 else:
  assert kind=='q' and (i,j) in q and q[(i,j)]>0
  demand+=w*q[(i,j)];S+=w*(((R,C)[i]>>j)&1)
marks=((11,7),(12,12),(14,24),(17,27),(20,9))
mx=[int(max(S[((R>>i)&(C>>j)&1)!=0])) for i,j in marks]+[int(max(S))]
assert mx==c['maximum'][:6]
gap=demand-sum(mx[:5])-5*mx[5]
assert gap==c['gap'] and gap>0
print(f'PASS: exact fixed-opening gap {gap}/{c["scale"]}; {len(R)} boxes')

from itertools import combinations
M=mx[-1]
deltas=[M-x for x in mx[:5]]
opts=[]
for k in range(1,6):
 for group in combinations(range(5),k):
  opts.append((set(group), min(deltas[i] for i in group)))
best_one=max(len(g)*v for g,v in opts)
ranked=sorted((len(a)*(u-v)+len(b)*v,tuple(sorted(i+1 for i in a)),tuple(sorted(i+1 for i in b)))
              for a,u in opts for b,v in opts if a<b)
reduction,small,large=ranked[-1]
assert (best_one,reduction,small,large)==(1748552,2567312,(1,4),(1,2,4,5))
assert demand==207830022
assert demand-(10*M-reduction)==253564
print("PASS: disjoint-tariff Hall compression; exact excess 253564/1000000")
