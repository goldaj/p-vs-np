"""Standard-library verification; no numerical solver."""
import json
from collections import Counter
from pathlib import Path
w=json.loads(Path(__file__).with_name('marginal_witness.json').read_text())
K=w['denominator']
assert K>0
F=(1<<30)-1
m=[F^(sum(1<<(5*d+(y-d*x)%5) for d in range(5))+(1<<(25+x))) for x in range(5) for y in range(5)]
def check(x,y):
 assert x>0 and y>0
 assert x==sum((1<<i) for i in range(25) if (m[i]&y)==y)
 q=F
 for i in range(25):
  if (x>>i)&1:q&=m[i]
 assert q==y
ax,ay=w['anchor'];check(ax,ay)
assert ax.bit_count()==8 and ay.bit_count()==5
row=[0]*25; cell=[[0]*30 for _ in range(25)]; types=Counter()
for x,y,c in w['witness']:
 check(x,y)
 assert c>0
 a=x.bit_count()*y.bit_count()
 types[a]+=c
 for i in range(25):
  if not (x>>i)&1: continue
  mask=y & ~ (ay if (ax>>i)&1 else 0)
  row[i]+=c*mask.bit_count()
  for j in range(30):
   if (mask>>j)&1:cell[i][j]+=c
assert types==Counter({40:K,44:K,49:2*K,50:7*K,54:2*K})
assert all(row[i]>=K*(24-(5 if (ax>>i)&1 else 0)) for i in range(25))
assert all(sum(cell[i][j] for i in range(25))>=K*(20-(8 if (ay>>j)&1 else 0)) for j in range(30))
bad=sum(((m[i]>>j)&1) and not (((ax>>i)&1) and ((ay>>j)&1)) and cell[i][j]<K for i in range(25) for j in range(30))
print('exact row-and-column witness; residual cells individually undercovered:',bad)
