import json
import numpy as np

def matrices():
 M=np.array([34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022848,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688],dtype=np.uint32)
 K=np.fromfile('boxes.bin',dtype='<u4').reshape(-1,2)
 pairs=json.load(open('demand.json'))
 D=np.array([x[1] for x in pairs],dtype=np.int16)
 # 601 cells, each followed by their row position, then 30 column positions.
 rs=[];cs=[]
 for i in range(25):
  for j in range(30):
   if not int(M[i])>>j&1: rs.append(1<<i);cs.append(1<<j)
  rs.append(1<<i);cs.append(0)
 for j in range(30):rs.append(0);cs.append(1<<j)
 rs=np.array(rs,dtype=np.uint32);cs=np.array(cs,dtype=np.uint32)
 B=np.empty((len(K),len(rs)),np.float32)
 for a in range(0,len(K),4096):
  k=K[a:a+4096]
  B[a:a+len(k)]=((k[:,0:1]&rs)==rs)&((k[:,1:2]&cs)==cs)
 assert B.shape==(362765,656) and D.shape==(969,656) and B.max(axis=0).min()==1
 return K,pairs,D,B
