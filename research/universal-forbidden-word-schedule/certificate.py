"""Generate and independently validate a constructive 10-slot certificate."""
from itertools import combinations
from pathlib import Path
import json,sys
A='0123042134'
ALL=(1<<32)-1
MASK=[sum(1<<j for j in range(32) if j>>i&1) for i in range(5)]

def check(certs):
 assert len(certs)==155
 covered=set()
 for key,(start,edges) in certs.items():
  expected=tuple(map(int,key.split(',')))
  assert 0<=start<10 and len(edges)==10
  for i,(l,r) in enumerate(edges):assert i<l<=11 and i<r<=11
  # Independent scalar execution, without SAT or vectorized bit operations.
  for u in range(32):
   rejected=[]
   for x in range(32):
    i=start
    while i<10:i=edges[i][((x^u)>>int(A[i]))&1]
    if i==10:rejected.append(x)
   assert rejected==sorted(x^u for x in expected)
   covered.add(tuple(rejected))
 assert covered==set(combinations(range(32),3))
 print('Validated 155 schedules with 32 translations each; all 4960 triples covered.')

def generate():
 from target_sat import Tester,bind,P,S,c_int,c_uint64,probes
 from ctypes import POINTER,byref as REF
 certs={}
 t=Tester(A,5,5000)
 model=bind('solver_get_model',P,P,P)
 eval_=bind('model_eval',c_int,P,P,P,c_int,POINTER(P))
 get=bind('get_numeral_uint64',c_int,P,P,POINTER(c_uint64))
 mk=bind('mk_const',P,P,P,P); sym=bind('mk_string_symbol',P,P,S)
 for bad in probes(5):
  mask=ALL^sum(1<<j for j in bad)
  assert t.check(mask)==1, bad
  m=model(t.c,t.s);v=[]
  for i in range(10):
   x=mk(t.c,sym(t.c,f'f{i}'.encode()),t.sort)
   out=P(); k=c_uint64()
   assert eval_(t.c,m,x,True,REF(out)) and get(t.c,out,REF(k))
   v.append(k.value)
  v.extend((0,ALL))
  edges=[]
  for i,b in enumerate(A):
   p=MASK[int(b)]
   edges.append([next(j for j in range(i+1,12) if (v[j]&q)==(v[i]&q)) for q in (ALL^p,p)])
  certs[','.join(map(str,bad))]=[v.index(mask),edges]
 t.close()
 return certs

if __name__=='__main__':
 path=Path('FIVE_BIT_CERTIFICATE.json')
 if len(sys.argv)>1 and sys.argv[1]=='generate':
  certs=generate()
  check(certs)
  path.write_text(json.dumps(certs,sort_keys=True,indent=None,separators=(',',':'))+'\n')
 else:check(json.loads(path.read_text()))
