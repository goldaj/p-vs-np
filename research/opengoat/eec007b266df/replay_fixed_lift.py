"""Linear mod-9 lifting for one fixed Q witness and one fixed mod-3 witness."""

e = {3: -6, 5: -2, 6: 0, 9: 4, 10: 0, 12: -2, 17: 4, 18: -6, 20: 4, 24: -2, 33: 0, 34: 4, 36: 0, 40: 0, 48: 0, 65: 0, 66: 4, 68: 0, 72: 0, 80: 0, 96: -2, 129: 0, 130: 4, 132: 0, 136: 0, 144: 0, 160: -2, 192: -2}
import sys
from itertools import combinations as C
from math import comb
f = {3: 0, 5: 1, 6: 0, 7: 2, 9: 1, 10: 0, 11: 2, 12: 1, 13: 1, 14: 2, 17: 1, 18: 0, 19: 2, 20: 1, 21: 1, 22: 2, 24: 1, 25: 1, 26: 2, 28: 1, 33: 0, 34: 1, 35: 0, 36: 0, 37: 0, 38: 0, 40: 0, 41: 0, 42: 2, 44: 0, 48: 0, 49: 0, 50: 0, 52: 2, 56: 0, 65: 0, 66: 1, 67: 0, 68: 0, 69: 0, 70: 0, 72: 0, 73: 0, 74: 2, 76: 0, 80: 0, 81: 0, 82: 0, 84: 2, 88: 0, 96: 1, 97: 0, 98: 1, 100: 2, 104: 2, 112: 2, 129: 0, 130: 1, 131: 0, 132: 0, 133: 0, 134: 0, 136: 0, 137: 0, 138: 2, 140: 0, 144: 0, 145: 0, 146: 0, 148: 2, 152: 0, 160: 1, 161: 0, 162: 1, 164: 2, 168: 2, 176: 2, 192: 1, 193: 0, 194: 1, 196: 2, 200: 2, 208: 2, 224: 0}
assert len(e)==28 and len(f)==84
p=[s for s in range(256) if s.bit_count()<(s^255).bit_count() or (s.bit_count()==4 and s<(s^255))]
R=[(1+sum(v for i,v in f.items() if s&i==i))%3 for s in range(256)]
assert all(R) and all((R[s]+R[s^255])%3==0 for s in range(256))
P=lambda n:[u*(1<<j) for u in (-1,1) for j in range(n+1)]
pairs={(-2,-18),(-4,-6),(2,-6),(-2,0),(1,0),(4,0),(-1,3),(2,3),(1,9),(-4,12),(4,36)}
Fx={};Jx={};opts=[]
for k,s in enumerate(p):
 t=s^255;n=s.bit_count();a=R[s];q=3*sum(v for i,v in e.items() if s&i==i);b=q-a
 vals=[a1 for a1 in P(n) if (a1-a)%3==0 and q-a1 in P(8-n)]
 if n==0:vals=[v for v in vals if v==1]
 if n==1:vals=[v for v in vals if v in (1,-2)]
 if n==2:vals=[v for v in vals if (v,q) in pairs]
 if not vals:
  print('Direct domain contradiction at mask',s,'Q',q,'required residue',a);sys.exit()
 if len(vals)==1: opts.append({((vals[0]-a)//3)%3})
 else:opts.append({((v-a)//3)%3 for v in vals})
 Fx[s]=(k,a,3);Fx[t]=(k,b,-3)
 J=lambda a,b,n:(4*(8-2*n)*pow(a,5,9)+7*(q//3)*pow(a,5,9)*pow(b,5,9))%9
 Jx[s]=(k,J(a,b,n),J(a+3,b-3,n)-J(a,b,n));Jx[t]=(k,J(b,a,8-n),J(b-3,a+3,8-n)-J(b,a,8-n))
 assert all((J(a+3*u,b-3*u,n)-Jx[s][1]-u*Jx[s][2])%9==0 for u in range(3))
 assert all((J(b-3*u,a+3*u,8-n)-Jx[t][1]-u*Jx[t][2])%9==0 for u in range(3))
n=len(p);A=[];orig=[]
def keep(arr,moves,tag):
 c=0;r=[0]*(n+1)
 for s,v in moves:
  k,d,a=arr[s];c+=v*d;r[k]+=v*a
 if c%3:
  print('Constant contradiction',tag,c);sys.exit()
 A.append([x//3%3 for x in r[:-1]]+[(-c//3)%3]);orig.append(tag)
for s in range(256):
 k=s.bit_count()
 if k<=3:continue
 keep(Fx,[(s,1)]+[(t,-(-1)**(3-t.bit_count())*comb(k-t.bit_count()-1,3-t.bit_count())) for t in range(256) if s&t==t and t.bit_count()<=3],f'cubic:{s}')
for i,j in C(range(8),2):
 m=(1<<i)|(1<<j)
 keep(Jx,[(s,(-1)**((s&m).bit_count())) for s in range(256)],f'Walsh:{i},{j}')
for i,x in enumerate(opts):
 if len(x)==1: A.append([int(i==j) for j in range(n)]+[next(iter(x))]);orig.append(f'domain:{p[i]}')
rank=0;piv=[]
witness=[[int(i==j) for j in range(len(A))] for i in range(len(A))]
initial=[row[:] for row in A]
for i in range(n):
 t=next((k for k in range(rank,len(A)) if A[k][i]),None)
 if t is None:continue
 A[rank],A[t]=A[t],A[rank]
 witness[rank],witness[t]=witness[t],witness[rank]
 a=A[rank][i]
 witness[rank]=[a*x%3 for x in witness[rank]]
 r=A[rank]=[(A[rank][i]*x)%3 for x in A[rank]]
 for j,w in enumerate(A):
  if j!=rank and w[i]:
   witness[j]=[(x-w[i]*y)%3 for x,y in zip(witness[j],witness[rank])]
   A[j]=[(x-w[i]*y)%3 for x,y in zip(w,r)]
 piv.append(i);rank+=1
 if any(not any(r[:-1]) and r[-1] for r in A[rank:]):
  bad=[j for j in range(rank,len(A)) if not any(A[j][:-1]) and A[j][-1]]
  j=min(bad,key=lambda j:sum(x!=0 for x in witness[j]))
  co=witness[j]; assert [sum(a*r[i] for a,r in zip(co,initial))%3 for i in range(n+1)]==A[j]
  print('GF(3) linear inconsistency after pivot rank',rank,'among',len(A),'rows')
  print('Exact replay support',[(name,a) for name,a in zip(orig,co) if a], 'rhs',A[j][-1]);sys.exit()
print('Linear consistency; free variables',n-rank,'with domain sizes',[len(x) for x in opts].count(2),[len(x) for x in opts].count(3))
