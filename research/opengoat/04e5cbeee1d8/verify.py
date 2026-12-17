"""Independently verify the exact convex-mixture certificate. Python stdlib only."""
import hashlib, json, pathlib, sys
p=pathlib.Path(sys.argv[1] if len(sys.argv)>1 else pathlib.Path(__file__).with_name('certificate.json'))
raw=p.read_bytes()
c=json.loads(raw)
D=int(c['denominator'])
assert D>0
M=(34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688)
marks=((2,18),(11,7),(12,12),(14,24),(17,27),(20,9))
def legal(i,j):return not (M[i]>>j&1)
def mask(xs):return sum(1<<i for i in xs)
def box(rows):
 return mask(rows),mask(j for j in range(30) if all(legal(i,j) for i in rows))
base=(box((0,1,5,6,13,23)),box((3,5,10,19)),box((5,9,15,16,21)))
assert base[0][1]==mask((2,4,7,8,12,19,23,24,28))
a=[[0]*30 for _ in range(25)]
rr=[0]*25
cc=[0]*30
def add(I,J,w):
 for i in I:
  rr[i]+=w
  for j in J:a[i][j]+=w
 for j in J:cc[j]+=w
def expand(r,c):
 I=[i for i in range(25) if r>>i&1]
 J=[j for j in range(30) if c>>j&1]
 assert I and J and mask(I)==r and mask(J)==c
 assert J==[j for j in range(30) if all(legal(i,j) for i in I)]
 assert I==[i for i in range(25) if all(legal(i,j) for j in J)]
 return I,J
for r,c0 in base:add(*expand(r,c0),D)
group=[0]*7
support=[0]*7
seen=set()
for k,r,c0,n in c['weights']:
 assert 0<=k<=6 and (k,r,c0) not in seen
 seen.add((k,r,c0))
 w=int(n); assert w>0
 I,J=expand(r,c0); assert 5 not in I
 if k<5:
  i,j=marks[k+1]
  assert i in I and j in J
 if k==6:
  assert len(I)==7 and 2 in I and 18 in J
 group[k]+=w; support[k]+=1
 add(I,J,w)
assert group==[D,D,D,D,D,5*D,D]
total=sum(legal(i,j) for i in range(25) for j in range(30))
assert all(a[i][j]>=D for i in range(25) for j in range(30) if legal(i,j))
assert all(x>=3*D for x in rr+cc)
print('PASS: exact cell cover and quotas, cells=%d, groups=%s, denominator digits=%d, sha256=%s' %
 (total,support,len(str(D)),hashlib.sha256(raw).hexdigest()))
