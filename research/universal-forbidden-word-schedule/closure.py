import sys
from pathlib import Path
from collections import Counter
def partitions(n):
 def generate(a, counts):
  if len(a)==2*n:
   yield a; return
  for i in range(min(n,len(counts)+1)):
   c=counts[i] if i<len(counts) else 0
   if c<2:
    yield from generate(a+(i,), counts[:i]+(c+1,)+counts[i+1:])
 return list(generate((),()))
four=partitions(4);five=partitions(5)
assert (len(four),len(five))==(105,945)
def strip(a,j):
 d={}
 return tuple(d.setdefault(k,len(d)) for k in a if k!=j)
refs={a:i for i,a in enumerate(four)}
counts={}
for f in sorted(Path(sys.argv[1]).iterdir()):
 if not f.name.isdigit():continue
 for row in f.read_text().splitlines():
  i,v,*n=row.split()
  assert int(i) not in counts
  counts[int(i)]=(int(v),int(n[0])) if v!='skipped' else (-1,0)
def support(a):
 return [refs[strip(a,j)] for j in range(5)]
good4={i for i,(v,n) in counts.items() if v==35}
possible4=good4|(set(range(105))-counts.keys())
lowfive=[a for a in five if set(support(a))<=good4]
upfive=[a for a in five if set(support(a))<=possible4]
print(f'{len(counts)} rows; {sum(n for v,n in counts.values())} states; 4d universal on required subset: {len(good4)}; 5d necessary-test survivors: {len(lowfive)}..{len(upfive)}')
print('candidate four-face failure multiplicity',Counter(sum(j not in possible4 for j in support(a)) for a in five))
if len(counts)==105:
 print('survivors')
 for a in upfive:print(''.join(map(str,a)))
