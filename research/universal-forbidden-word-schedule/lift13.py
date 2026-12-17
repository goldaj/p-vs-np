"""Insert an unreachable extra node, then generate only the five missing cases."""
from pathlib import Path
import json
from itertools import chain
import certificate13 as cert
from target_sat import probes
old='012345012345'; p=8
assert cert.A[:p]+cert.A[p+1:]==old
shift=lambda i:i+(i>=p)
ans={}
for file in Path('cert-six').glob('*.json'):
 for key,(start,e) in json.loads(file.read_text()).items():
  assert key not in ans
  f=[list(map(shift,row)) for row in e]
  f.insert(p,[13,13])
  ans[key]=[shift(start),f]
assert len(ans)==646
out=Path('lift13-out.json')
out.write_text(json.dumps(ans,separators=(',',':'))+'\n')
for i,bad in enumerate(probes(6)):
 if ','.join(map(str,bad)) not in ans:
  cert.generate(i,i+1,str(out))
final=json.loads(out.read_text());cert.check(final)
Path('CERTIFICATE_THIRTEEN.json').write_text(json.dumps(final,sort_keys=True,separators=(',',':'))+'\n')
