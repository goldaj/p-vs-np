"""Recompute the seven-bit deletion cover; optionally replay all SAT tests."""
import argparse,json
from pathlib import Path
from itertools import combinations
def partitions(n):
 def go(s,counts):
  if len(s)==2*n:
   yield s;return
  for i in range(min(n,len(counts)+1)):
   j=counts[i] if i<len(counts) else 0
   if j<2:yield from go(s+str(i),counts[:i]+(j+1,)+counts[i+1:])
 return go('',())
def restrict(s,exclude):
 d={}
 return ''.join(d.setdefault(i,str(len(d))) for i in s if i not in exclude)
def verify(replay):
 root=Path(__file__).parent
 survivors5={x for x in (root/'FIVE_FACE_RESULTS.txt').read_text().splitlines() if len(x)==10 and x.isdigit()}
 bad=[json.loads(line) for line in (root/'seven_lower_independent.jsonl').read_text().splitlines()]
 assert len(survivors5)==178 and len(bad)==46
 assert all(r['result']==-1 for r in bad)
 if replay:
  from independent_cnf import CNF
  for r in bad:
   m=CNF(r['schedule'],r['forbidden'],30000)
   assert (m.variables,m.clauses)==(r['variables'],r['clauses'])
   assert m.check()==-1,r
   m.close()
 total=passed5=passed46=0
 bad5={r['schedule'] for r in bad if len(r['schedule'])==10}
 bad6={r['schedule'] for r in bad if len(r['schedule'])==12}
 assert len(bad5)+len(bad6)==len(bad)
 for s in partitions(7):
  total+=1
  five={restrict(s,d) for d in combinations('0123456',2)}
  if not five<=survivors5:continue
  passed5+=1
  if five&bad5:continue
  six={restrict(s,d) for d in '0123456'}
  if six&bad6:continue
  passed46+=1
 assert (total,passed5,passed46)==(135135,4170,0)
 print(total,passed5,passed46,'replayed',replay)
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--solve',action='store_true')
 verify(p.parse_args().solve)
