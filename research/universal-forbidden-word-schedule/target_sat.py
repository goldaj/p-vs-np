"""Fixed schedule exact realizability, as a QF_BV SAT problem."""
import sys
from ctypes import *
lib=CDLL('libz3.so.4')
P=c_void_p; S=c_char_p
def bind(name,typ,*arg):
 f=getattr(lib,'Z3_'+name); f.restype=typ; f.argtypes=list(arg); return f
class Tester:
 def __init__(self,a,n,timeout=450):
  w=1<<n
  allbits=(1<<w)-1
  masks=[sum(1<<j for j in range(w) if j>>i&1) for i in range(n)]
  cfg=bind('mk_config',P)()
  bind('set_param_value',None,P,S,S)(cfg,b'timeout',str(timeout).encode())
  self.c=c=bind('mk_context',P,P)(cfg)
  bind('del_config',None,P)(cfg)
  sym=bind('mk_string_symbol',P,P,S)
  self.s=s=bind('mk_solver_for_logic',P,P,P)(c,sym(c,b'QF_BV'))
  bind('solver_inc_ref',None,P,P)(c,s)
  self.sort=sort=bind('mk_bv_sort',P,P,c_uint)(c,w)
  self.goal=bind('mk_const',P,P,P,P)(c,sym(c,b'goal'),sort)
  nodes=[f'f{i}' for i in range(len(a))]
  esc=lambda k:f'(_ bv{k} {w})'
  text=[f'(declare-fun {f} () (_ BitVec {w}))' for f in nodes+['goal']]
  for i,x in reversed(list(enumerate(a))):
   f=nodes[i]; suffix=nodes[i+1:]+[esc(0),esc(allbits)]
   for mask in [masks[int(x)], allbits^masks[int(x)]]:
    m=esc(mask)
    text.append('(assert (or '+' '.join(f'(= (bvand {f} {m}) (bvand {h} {m}))' for h in suffix)+'))')
  text.append('(assert (or '+' '.join(f'(= {f} goal)' for f in nodes)+'))')
  bind('solver_from_string',None,P,P,S)(c,s,'\n'.join(text).encode())
 def check(self,mask):
  c,s=self.c,self.s
  v=bind('mk_unsigned_int64',P,P,c_uint64,P)(c,mask,self.sort)
  eq=bind('mk_eq',P,P,P,P)(c,self.goal,v)
  a=(P*1)(eq)
  return bind('solver_check_assumptions',c_int,P,P,c_uint,POINTER(P))(c,s,1,a)
 def close(self):
  bind('solver_dec_ref',None,P,P)(self.c,self.s)
  bind('del_context',None,P)(self.c)

def probes(n):
 size=1<<n
 p=set()
 for i in range(1,size):
  for j in range(i+1,size):
   p.add(min(tuple(sorted((k,i^k,j^k))) for k in (0,i,j)))
 def difficulty(t):
  widths=[(t[i]^t[j]).bit_count() for i,j in [(0,1),(0,2),(1,2)]]
  return (min(widths),sum(widths),max(widths))
 return sorted(p,key=lambda t:(difficulty(t),t),reverse=True)

if __name__=='__main__':
 schedules=[s.strip() for s in open(sys.argv[1]) if len(s.strip())==10]
 assert len(schedules)==178
 for a in schedules[int(sys.argv[2]):int(sys.argv[3])]:
  tester=Tester(a,5)
  unknown,total=0,0
  for t in probes(5):
   mask=((1<<32)-1)^sum(1<<j for j in t)
   result=tester.check(mask)
   total+=1
   if result==-1:
    print(a,'excluded',t,'after',total,'unknown',unknown,flush=True)
    break
   unknown+=result==0
  else:print(a,'complete',total,'unknown',unknown,flush=True)
  tester.close()
