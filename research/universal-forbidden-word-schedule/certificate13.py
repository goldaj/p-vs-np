"""Generate and independently validate a constructive 10-slot certificate."""
from itertools import combinations
from pathlib import Path
import json,sys
A='0123450102345'
N=6
NODES=len(A)
SIZE=1<<N
COUNT=(SIZE-1)*(SIZE-2)//6
ALL=(1<<SIZE)-1
MASK=[sum(1<<j for j in range(SIZE) if j>>i&1) for i in range(N)]

def check(certs):
 assert len(certs)==COUNT
 covered=set()
 for key,(start,edges) in certs.items():
  expected=tuple(map(int,key.split(',')))
  assert 0<=start<NODES and len(edges)==NODES
  for i,(l,r) in enumerate(edges):assert i<l<=NODES+1 and i<r<=NODES+1
  # Independent scalar execution, without SAT or vectorized bit operations.
  for u in range(SIZE):
   rejected=[]
   for x in range(SIZE):
    i=start
    while i<NODES:i=edges[i][((x^u)>>int(A[i]))&1]
    if i==NODES:rejected.append(x)
   assert rejected==sorted(x^u for x in expected)
   covered.add(tuple(rejected))
 assert covered==set(combinations(range(SIZE),3))
 print(f'Validated {COUNT} wirings and all {SIZE*(SIZE-1)*(SIZE-2)//6} forbidden triples.')

def generate(begin,end,path):
 from target_sat import Tester,bind,P,S,c_int,c_uint64,probes
 from ctypes import POINTER,byref as REF
 certs={}
 t=Tester(A,N,7000)
 model=bind('solver_get_model',P,P,P)
 eval_=bind('model_eval',c_int,P,P,P,c_int,POINTER(P))
 get=bind('get_numeral_uint64',c_int,P,P,POINTER(c_uint64))
 mk=bind('mk_const',P,P,P,P); sym=bind('mk_string_symbol',P,P,S)
 outpath=Path(path)
 certs=json.loads(outpath.read_text()) if outpath.exists() else {}
 for bad in probes(N)[begin:end]:
  key=','.join(map(str,bad))
  if key in certs:continue
  mask=ALL^sum(1<<j for j in bad)
  status=t.check(mask)
  if status!=1:
   print(bad,status,flush=True)
   continue
  m=model(t.c,t.s);v=[]
  for i in range(NODES):
   x=mk(t.c,sym(t.c,f'f{i}'.encode()),t.sort)
   out=P(); k=c_uint64()
   assert eval_(t.c,m,x,True,REF(out)) and get(t.c,out,REF(k))
   v.append(k.value)
  v.extend((0,ALL))
  edges=[]
  for i,b in enumerate(A):
   p=MASK[int(b)]
   edges.append([next(j for j in range(i+1,NODES+2) if (v[j]&q)==(v[i]&q)) for q in (ALL^p,p)])
  certs[key]=[v.index(mask),edges]
  tmp=outpath.with_suffix('.tmp')
  tmp.write_text(json.dumps(certs,sort_keys=True,separators=(',',':'))+'\n');tmp.replace(outpath)
 t.close()
 return certs

if __name__=='__main__':
 if sys.argv[1]=='generate':generate(int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
 else:
  merged={}
  for path in sys.argv[2:]:
   for k,v in json.loads(Path(path).read_text()).items():
    assert k not in merged
    merged[k]=v
  check(merged)
  Path('CERTIFICATE_THIRTEEN.json').write_text(json.dumps(merged,sort_keys=True,separators=(',',':'))+'\n')
