"""Independent propositional encoding: truth at each node and explicit edges."""
import ctypes as C
from pathlib import Path
import sys
import ast
L=C.CDLL('libz3.so.4'); P=C.c_void_p; S=C.c_char_p
def z(s,ret,*args):
 f=getattr(L,'Z3_'+s); f.restype=ret; f.argtypes=args; return f
class CNF:
 def __init__(self,a,bad,timeout=10000):
  n=max(map(int,a))+1
  top=0
  def fresh():
   nonlocal top
   top+=1
   return top
  f=[[fresh() for _ in range(1<<n)] for _ in range(len(a))]
  clause=[]
  choice=[];self.choice=choice
  for i,xi in enumerate(map(int,a)):
   choice.append([])
   for b in [0,1]:
    edges=[fresh() for j in range(i+1,len(a)+2)]
    clause.append(edges)
    choice[i].append(list(zip(edges,range(i+1,len(a)+2))))
    for e,j in zip(edges,range(i+1,len(a)+2)):
     for x,y in enumerate(f[i]):
      if (x>>xi)&1!=b:continue
      if j==len(a):clause.append([-e,-y])
      elif j==len(a)+1:clause.append([-e,y])
      else:clause.extend(([-e,-y,f[j][x]],[-e,y,-f[j][x]]))
  starts=[fresh() for _ in a];clause.append(starts);self.starts=starts
  for e,row in zip(starts,f):
   clause.extend([[-e, -y if x in bad else y] for x,y in enumerate(row)])
  cfg=z('mk_config',P)()
  z('set_param_value',None,P,S,S)(cfg,b'timeout',str(timeout).encode())
  self.c=c=z('mk_context',P,P)(cfg);z('del_config',None,P)(cfg)
  self.s=s=z('mk_solver',P,P)(c);z('solver_inc_ref',None,P,P)(c,s)
  def name(i):return f'v{i}' if i>0 else f'(not v{-i})'
  def statement(row):return '(assert (or '+' '.join(map(name,row))+'))'
  body=[f'(declare-fun v{i} () Bool)' for i in range(1,top+1)]+[statement(row) for row in clause]
  z('solver_from_string',None,P,P,S)(c,s,'\n'.join(body).encode())
  self.variables=top;self.clauses=len(clause)
 def check(self):return z('solver_check',C.c_int,P,P)(self.c,self.s)
 def wiring(self):
  c,s=self.c,self.s
  m=z('solver_get_model',P,P,P)(c,s)
  sort=z('mk_bool_sort',P,P)(c)
  sym=z('mk_string_symbol',P,P,S)
  mk=z('mk_const',P,P,P,P)
  ev=z('model_eval',C.c_int,P,P,P,C.c_bool,C.POINTER(P))
  value=z('get_bool_value',C.c_int,P,P)
  def true(i):
   out=P()
   assert ev(c,m,mk(c,sym(c,f'v{i}'.encode()),sort),True,C.byref(out))
   return value(c,out)==1
  return next(i for i,e in enumerate(self.starts) if true(e)),[[next(j for e,j in row if true(e)) for row in choices] for choices in self.choice]
 def close(self):
  z('solver_dec_ref',None,P,P)(self.c,self.s);z('del_context',None,P)(self.c)

if __name__=='__main__':
 a=sys.argv[1]
 t=tuple(map(int,sys.argv[2].split(',')))
 obj=CNF(a,t,int(sys.argv[3]) if len(sys.argv)>3 else 10000)
 print(a,t,obj.check(),obj.variables,obj.clauses,flush=True)
 obj.close()
