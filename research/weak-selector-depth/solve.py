"""Bounded Z3 C API run; solver timeout is not a certificate."""
from ctypes import *
from pathlib import Path
import sys,time
lib=CDLL('libz3.so.4')
def bind(name,typ,*arg):
    v=getattr(lib,'Z3_'+name);v.restype=typ;v.argtypes=list(arg);return v
P=c_void_p;S=c_char_p
cfg=bind('mk_config',P)()
bind('set_param_value',None,P,S,S)(cfg,b'timeout',sys.argv[2].encode())
ctx=bind('mk_context',P,P)(cfg)
s=bind('mk_solver',P,P)(ctx);bind('solver_inc_ref',None,P,P)(ctx,s)
src=Path(sys.argv[1]).read_text().splitlines();_,_,V,C=src[0].split()
body=[f'(declare-fun x{i} () Bool)' for i in range(1,int(V)+1)]
def literal(i):return f'x{i}' if i>0 else f'(not x{-i})'
for l in src[1:]:
    clause=list(map(int,l.split()))[:-1]
    body.append('(assert (or '+' '.join(map(literal,clause))+'))')
assert len(src)-1==int(C)
start=time.monotonic()
bind('solver_from_string',None,P,P,S)(ctx,s,'\n'.join(body).encode())
ans=bind('solver_check',c_int,P,P)(ctx,s)
print('result',ans,'seconds',round(time.monotonic()-start,3),flush=True)
if ans==0:print(bind('solver_get_reason_unknown',S,P,P)(ctx,s).decode(),flush=True)
if ans==1:
    m=bind('solver_get_model',P,P,P)(ctx,s)
    Path(sys.argv[1]+'.model').write_bytes(bind('model_to_string',S,P,P)(ctx,m))
