from functools import lru_cache
def table(n,e,max_depth=12):
 q=(e//2+1)*n-(1 if e%2 else 3)
 def parts(n,s,b=0):
  if n==0:
   if s==0: yield ()
   return
  for x in range(b,s//n+1):
   yield from ((x,)+w for w in parts(n-1,s-x,x))
 def edit(w,i,d):return tuple(sorted(w[:i]+(w[i]+d,)+w[i+1:]))
 @lru_cache(None)
 def solve(w,l,k):
  if l+w[1]+w[2]>e:return True
  if not k:return False
  return any(solve(edit(w,i,1),l,k-1) and solve(edit(w,i,-1),l+1,k-1)
             for i in range(n) if i==0 or w[i]!=w[i-1])
 # Enumerate first three explicitly to bound surplus before partitioning tail.
 R=set()
 for x in range(q//n+1):
  for y in range(x,(q-x)//(n-1)+1):
   for z in range(max(y,e+1-y),(q-x-y)//(n-2)+1):
    for w in parts(n-3,q-x-y-z,z):R.add((x,y,z)+w)
 out=[len(R)]
 for k in range(1,max_depth+1):
  cand={edit(w,i,-1) for w in R for i in range(n) if w[i]>0}
  R={w for w in cand if solve(w,0,k)}
  out.append(len(R))
  if not R:break
 return out
for e in range(3,14):
 r=e//2+1; slack=r-(1 if e%2 else 2)
 K=e+(1 if e%2 else 0)
 N0=5+slack+2*K
 tables=[table(n,e,K) for n in range(5,N0+1)]
 print(e,K,N0,tables[-1],sum(w[-1]==0 for w in tables),flush=True)
 assert all(w[-1]==0 for w in tables)
