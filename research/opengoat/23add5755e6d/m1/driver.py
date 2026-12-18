import os,subprocess
from pathlib import Path
from slots import slot_certificate
s=open('solve.py').read();exec(s[:s.index('inters=')])
Path("lazy_best.tsv").write_text(Path("best.tsv").read_text())
cycles=[]
def from_disk():
 K=[]
 for l in open('lazy_best.tsv'):
  r,c,a,h=map(int,l.split()); K.append(({i for i in range(25) if r>>i&1},cols(c)))
 return K
def verify(K):
 assert len(K)==10
 a=[len(r)*len(c) for r,c in K];s=sum(a)
 assert max(a)==49 and 482<=s<=486 and any(len(r)==3 for r,c in K)
 assert all(572<=s+2*q for q in a)
 for r,c in K:
  assert c=={j for j in range(30) if all(Z[i]>>j&1 for i in r)} and r=={i for i in range(25) if all(Z[i]>>j&1 for j in c)}
 L=[(A,AC),(B,BC)]+K
 d=lambda i:sum(i in r for r,c in L);e=lambda j:sum(j in c for r,c in L)
 necessary=all(d(i)>=1 for i in range(25)) and all(e(j)+2>= (4 if j==28 else 3) for j in range(30))
 return L,necessary and e(28)==3 and all(d(i)>=2 for i in range(15,20))
for i in range(40):
 K=from_disk();L,ok=verify(K);v=slot_certificate(M,L)
 key=v.get("odd_cycle")
 print(i,"necessary",ok,"result",str(v)[:450],flush=True)
 if "anchors" in v and ok:
  print("VERIFIED FIXED PREFIX",K,flush=True);break
 if not key:
  print("No simple odd-cycle cut left",flush=True);break
 can=sorted(tuple(-1 if x is None else x for x in q) for q in key)
 if can not in cycles:cycles.append(can)
 with open("cuts.txt","w") as out:
  for row in cycles: print(len(row),*(v for t in row for v in t),file=out)
 subprocess.run(["./lazy_hunt",str(121843+i)],stdout=subprocess.DEVNULL,check=True)
