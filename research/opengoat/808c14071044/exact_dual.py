"""Check an exact integer obstruction from candidate sparse numerical marginals."""
import json
from pathlib import Path
import numpy as np
from fsolve_data import matrices
K, pairs, D, B = matrices()
z=np.load('dual_numeric.npz')
ix=z['bi']; bet=z['bet']; alp=z['alp']
assert len(ix)==len(bet) and len(alp)==len(D)
idx_b=ix[bet>1e-10]; idx_a=np.flatnonzero(alp>1e-10)
a=alp[idx_a]; b=bet[bet>1e-10]
print(json.dumps(dict(float_alpha_mass=float(a.sum()),float_beta_mass=float(b.sum()),opening_count=len(a),box_count=len(b))))
left=D[idx_a].astype(np.int64)
right=B[idx_b].astype(np.int64)
for s in (10**5,10**7,10**9):
  ai=np.maximum(0,np.floor(a*s).astype(np.int64)-1)
  bi=np.ceil(b*s).astype(np.int64)+1
  over=ai@left-bi@right
  m,cap=int(ai.sum()),int(bi.sum())
  print(json.dumps(dict(scale=s,opening_mass=m,competitor_mass=cap,largest_deficit=int(over.max()),mass_slack=10*m-cap)))
  if m>0 and cap<=10*m and over.max()<=0:
    obj={'opening_weights':[[*map(int,K[pairs[i][0]]),int(w)] for i,w in zip(idx_a,ai) if w],
         'competitor_weights':[[*map(int,K[j]),int(w)] for j,w in zip(idx_b,bi) if w],
         'opening_mass':m,'competitor_mass':cap,'demand_dimensions':D.shape[1],
         'largest_deficit':int(over.max()),'mass_slack':10*m-cap}
    Path('FARKAS.json').write_text(json.dumps(obj,indent=2)+'\n')
    break
