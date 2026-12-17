"""Standard-library-only verification of the 15-slot seven-bit certificate."""
import base64,gzip,hashlib,json
from itertools import combinations
from pathlib import Path
import sys
a='012345630421564'
N=15; Q=128
root=Path(__file__).parent
def check(certs):
 assert len(certs)==2667
 covered=set()
 for key,(start,e) in certs.items():
  expected=tuple(map(int,key.split(',')))
  assert tuple(sorted(set(expected)))==expected and len(expected)==3
  assert 0<=start<N and len(e)==N
  for i,(l,r) in enumerate(e):assert i<l<=N+1 and i<r<=N+1
  rejected=[]
  for x in range(Q):
   i=start
   while i<N:i=e[i][(x>>int(a[i]))&1]
   if i==N:rejected.append(x)
  assert tuple(rejected)==expected,(key,rejected)
  for u in range(Q):
   covered.add(tuple(sorted(x^u for x in expected)))
 assert covered==set(combinations(range(Q),3))
 print(f'{len(certs)} checked wirings, {Q*len(certs)} representative input evaluations, {len(covered)} triples covered.')
if __name__=='__main__':
 if len(sys.argv)>1:
  cert=json.loads(Path(sys.argv[1]).read_text())
 else:
  files=sorted(root.glob('SEVEN_WITNESS.part*.b64'))
  assert len(files)>=2
  raw=gzip.decompress(base64.b64decode(b''.join(f.read_bytes().strip() for f in files),validate=True))
  expected=(root/'SEVEN_WITNESS_SHA256.txt').read_text().split()[0]
  assert hashlib.sha256(raw).hexdigest()==expected
  cert=json.loads(raw)
 check(cert)
