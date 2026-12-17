"""Finite extensional test for expanding the tripleton into a block of letters."""
from independent_cnf import z,P,S,C
from concurrent.futures import ProcessPoolExecutor,as_completed
from itertools import combinations
def check(target,cats,timeout):
 A='012345630421564'; spec=4
 phys=[i for i in range(7) if i!=spec]
 universe=[(w,c) for w in range(64) for c in range(cats+1)]
 nv=0;cl=[]
 def fresh():
  nonlocal nv
  nv+=1
  return nv
 ans=[[fresh() for _ in universe] for _ in A]
 for i,label in enumerate(map(int,A)):
  alts=[fresh() for _ in range(cats)] if label==spec else []
  if alts:cl.append(alts)
  for b in (0,1):
   dest=list(range(i+1,len(A)+2))
   edges=[fresh() for j in dest]
   cl.append(edges)
   for e,j in zip(edges,dest):
    for k,(w,c) in enumerate(universe):
     y=ans[i][k]
     if alts:
      prefixes=[[-e,-p] for o,p in enumerate(alts) if (o==c)==bool(b)]
     else:
      if ((w>>phys.index(label))&1)!=b:continue
      prefixes=[[-e]]
     for p in prefixes:
      if j==len(A):cl.append(p+[-y])
      elif j==len(A)+1:cl.append(p+[y])
      else:cl.extend((p+[-y,ans[j][k]],p+[y,-ans[j][k]]))
 starts=[fresh() for _ in A];cl.append(starts)
 for e,row in zip(starts,ans):
  cl.extend([[-e,-y if x in target else y] for x,y in zip(universe,row)])
 cfg=z('mk_config',P)()
 z('set_param_value',None,P,S,S)(cfg,b'timeout',str(timeout).encode())
 c=z('mk_context',P,P)(cfg);z('del_config',None,P)(cfg)
 s=z('mk_solver',P,P)(c);z('solver_inc_ref',None,P,P)(c,s)
 def name(i):return f'v{i}' if i>0 else f'(not v{-i})'
 body=[f'(declare-fun v{i} () Bool)' for i in range(1,nv+1)]+[
  '(assert (or '+' '.join(map(name,row))+'))' for row in cl]
 z('solver_from_string',None,P,P,S)(c,s,'\n'.join(body).encode())
 r=z('solver_check',C.c_int,P,P)(c,s)
 z('solver_dec_ref',None,P,P)(c,s);z('del_context',None,P)(c)
 return (target,cats,r,nv,len(cl))
def job(args):return check(*args)
if __name__=='__main__':
 p=[(0,0),(1,62),(7,56),(21,42),(0,63),(0,2),(4,16),(31,47),(3,12),(30,45),(26,45),(5,30)]
 vals=[(((a,0),(b,0),(0,1)),2,12000) for a,b in p if a!=b]+[
        (((0,0),(a,1),(b,2)),3,12000) for a,b in p]
 with ProcessPoolExecutor(max_workers=8) as ex:
  for f in as_completed([ex.submit(job,q) for q in vals]):print(f.result(),flush=True)
