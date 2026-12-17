"""Generate and run a complete fixed-tree encoding using installed Z3 C API."""
import ctypes as C
import ctypes.util
from pathlib import Path
import sys
n, depth = 8, int(sys.argv[1]) if len(sys.argv)>1 else 6
limit = int(sys.argv[2]) if len(sys.argv)>2 else 85000
L = 1 << depth
s = ["(set-logic QF_BV)", f"(set-option :timeout {limit})", "(set-option :produce-models true)"]
def bv(x):return f"(_ bv{x} 4)"
def root_leftleaf(i):
    while i<L:i*=2
    return i
def val(a,i):return f"v{a}_{i}"
for i in range(L,2*L): s.append(f"(declare-const ls{i} (_ BitVec 4))")
for i in range(1,L):
    s.append(f"(declare-const gate{i} Bool)")
    s.append(f"(assert (bvule ls{root_leftleaf(2*i)} ls{root_leftleaf(2*i+1)}))")
s.append(f"(assert (bvule ls{L} {bv(1)}))")
for a in range(1<<n):
    target=bool((0x1669>>(a&15))&1)^bool((0x1669>>(a>>4))&1)
    for i in range(L,2*L):
        options=" ".join(f"(= ls{i} {bv(2*j+(0 if a>>j&1 else 1))})" for j in range(n))
        s.append(f"(define-const {val(a,i)} Bool (or {options}))")
    for i in range(L-1,0,-1):
        v,x,y=val(a,i),val(a,2*i),val(a,2*i+1)
        s.append(f"(declare-const {v} Bool)")
        s.append(f"(assert (= {v} (ite gate{i} (and {x} {y}) (or {x} {y}))))")
    s.append(f"(assert {'v'+str(a)+'_1' if target else '(not v'+str(a)+'_1)'})")
p=Path(__file__).with_name(f"depth_{depth}.smt2")
p.write_text("\n".join(s)+"\n",encoding="ascii")
lib=C.CDLL(C.util.find_library("z3"))
def fn(name,types,ret):
    f=getattr(lib,name);f.argtypes=types;f.restype=ret;return f
ptr=C.c_void_p
mkconf=fn("Z3_mk_config",[],ptr)
mkctx=fn("Z3_mk_context",[ptr],ptr)
eval_=fn("Z3_eval_smtlib2_string",[ptr,C.c_char_p],C.c_char_p)
c=mkctx(mkconf())
out=eval_(c,(p.read_text(encoding="ascii")+"(check-sat)\n").encode())
print(out.decode(),flush=True)
if out.strip()==b"sat":
    names=[f"ls{i}" for i in range(L,2*L)]+[f"gate{i}" for i in range(1,L)]
    print(eval_(c,("(get-value ("+" ".join(names)+"))").encode()).decode(),flush=True)
