"""Brute-force reference for bounded, randomly generated fixed prefixes."""
from slots import slot_certificate
import itertools,random
r=random.Random(44);nchecks=0
for k in range(500):
 m=[r.randrange(8) for _ in range(3)]
 z=lambda i,j: not m[i]>>j&1
 bx=[]
 for _ in range(3):
  i,j=r.randrange(3),r.randrange(3)
  if z(i,j):bx.append(({i},{j}))
 nodes=[(i,j,0) for i in range(3) for j in range(3) if z(i,j) and all(i not in a or j not in b for a,b in bx)]
 nodes += [(i,None,t) for i in range(3) for t in (0,1) if sum(i in a for a,b in bx)+t<3]
 nodes += [(None,j,t) for j in range(3) for t in (0,1) if sum(j in b for a,b in bx)+t<3]
 if len(nodes)>13:continue
 a=[(i,j) for i in range(3) for j in range(3) if z(i,j)]
 def ok(G):
  if len({n[:2] for n in G})!=len(G):return False
  for i,j in a:
   R={x for x,y,t in G if x is not None}|{i}; C={y for x,y,t in G if y is not None}|{j}
   if all(z(u,v) for u in R for v in C):return True
  return False
 want=False
 for v in itertools.product((0,1),repeat=len(nodes)):
  if ok([a for a,s in zip(nodes,v) if not s]) and ok([a for a,s in zip(nodes,v) if s]):
   want=True;break
 have="anchors" in slot_certificate(m,bx,3,set())
 assert have==want,(m,bx,have,want)
 nchecks+=1
print(nchecks,"exact brute orientation comparisons")
