from independent_cnf import CNF
from target_sat import probes
import sys,json
from pathlib import Path
out=Path(sys.argv[4]); cert=json.loads(out.read_text()) if out.exists() else {}
A=sys.argv[1]
for bad in probes(6)[int(sys.argv[2]):int(sys.argv[3])]:
 key=','.join(map(str,bad))
 if key in cert:continue
 t=CNF(A,bad,5000); status=t.check()
 if status==1:
  w=t.wiring()
  for x in range(64):
   i=w[0]
   while i<12:i=w[1][i][(x>>int(A[i]))&1]
   assert (i==12)==(x in bad)
  cert[key]=w
  tmp=out.with_suffix('.tmp')
  tmp.write_text(json.dumps(cert,sort_keys=True,separators=(',',':')));tmp.replace(out)
 else: print(bad,status,flush=True)
 t.close()
 if status==-1:break
