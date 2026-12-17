from fractions import Fraction as Q
from math import prod
def det(A):
 A=[row[:] for row in A]; d=Q(1)
 for j in range(len(A)):
  t=next((k for k in range(j,len(A)) if A[k][j]),None)
  if t is None:return Q(0)
  if j!=t:A[t],A[j]=A[j],A[t];d=-d
  p=A[j][j];d*=p
  for k in range(j+1,len(A)):
   a=A[k][j]/p
   for l in range(j+1,len(A)):A[k][l]-=a*A[j][l]
 return d
n=0; singular=0; cofs=0
for m in range(2,8):
 for seed in range(4):
  x=[Q(9+seed+i*i,seed+1) for i in range(m+1)]
  y=[Q(3+seed*3+j*(j+2),seed+2) for j in range(m+1)]
  B=[[1/(p+q) for q in y] for p in x]
  A=[row[1:] for row in B[1:]]
  U=[B[i][0] for i in range(1,m+1)];V=B[0][1:]
  roots={}
  rows=range(m)
  for i in rows:
   for j in rows:
    a=prod((x[0]-x[t+1])/(x[t+1]+y[0]) for t in rows if t!=i)
    b=prod((y[0]-y[t+1])/(x[0]+y[t+1]) for t in rows if t!=j)
    h=B[0][0]*(1-a*b)
    if h:roots[i,j]=1/h
  for g in set(roots.values())|{Q(0),Q(1),Q(-1)}:
   T=[[A[i][j]-g*U[i]*V[j] for j in rows] for i in rows]
   if not det(T): singular+=1;continue
   n+=1; Z=set()
   for i in rows:
    for j in rows:
     minor=[[T[k][l] for l in rows if l!=j] for k in rows if k!=i]
     cofs+=1
     if not det(minor):Z.add((i,j))
   assert Z=={ij for ij,r in roots.items() if r==g}
   assert len(Z)==len({i for i,j in Z})==len({j for i,j in Z})
print(n,singular,cofs)
