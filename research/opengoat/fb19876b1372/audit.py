"""Early restriction ties in random signed 3-CNF, deterministic exact audit."""
import argparse
from collections import Counter
from itertools import combinations
import json
import random

def reduce(F, assign):
    return {tuple(l for l in c if -l not in assign)
            for c in F if not any(l in assign for l in c)}

def saturate(F):
    while True:
        if () in F:
            return {()}
        units={c[0] for c in F if len(c)==1}
        if units:
            if any(-l in units for l in units):
                return {()}
            F=reduce(F,units)
            continue
        signs={l for c in F for l in c}
        pure={l for l in signs if -l not in signs}
        if pure:
            F=reduce(F,pure)
            continue
        # All residual clauses have length two or three; removing a 3-clause
        # subsumed by a 2-clause can expose new pure literals.
        G={c for c in F if len(c)!=3 or not any(p in F for p in combinations(c,2))}
        if G==F:
            return F
        F=G

def connected(F):
    if not F or () in F:
        return False
    nbr={}
    for c in F:
        a,*tail=map(abs,c)
        nbr.setdefault(a,set())
        for b in tail:
            nbr[a].add(b)
            nbr.setdefault(b,set()).add(a)
    seen=set()
    todo=[next(iter(nbr))]
    while todo:
        a=todo.pop()
        if a not in seen:
            seen.add(a)
            todo.extend(nbr[a]-seen)
    return seen==nbr.keys()

def degrees(F):
    return Counter(abs(l) for c in F for l in c)

def restrict(F,l):
    return saturate(reduce(F,{l}))

def colored_graph(F):
    d=sorted(degrees(F))
    tags=[("l",l) for x in d for l in (x,-x)]+[("c",c) for c in sorted(F)]
    ix={tag:i for i,tag in enumerate(tags)}
    graph=[set() for _ in tags]
    def edge(a,b):
        u,v=ix[a],ix[b]
        graph[u].add(v)
        graph[v].add(u)
    for x in d:
        edge(("l",x),("l",-x))
    for c in F:
        for l in c:
            edge(("c",c),("l",l))
    return graph,[0 if t=="l" else 1 for t,_ in tags]

def iso(F,G):
    if F==G:
        return True
    A,a=colored_graph(F)
    B,b=colored_graph(G)
    if len(A)!=len(B):
        return False
    while True:
        if Counter(a)!=Counter(b):
            return False
        old=len(set(a))
        labels={}
        def refine(X,c):
            out=[]
            for i,N in enumerate(X):
                s=(c[i],tuple(sorted(c[j] for j in N)))
                out.append(labels.setdefault(s,len(labels)))
            return out
        a,b=refine(A,a),refine(B,b)
        if Counter(a)!=Counter(b):
            return False
        if len(set(a))==old:
            break
    groups={}
    for v,c in enumerate(b):
        groups.setdefault(c,[]).append(v)
    order=sorted(range(len(a)),key=lambda i:(len(groups[a[i]]),-len(A[i]),i))
    # Iterative backtracking avoids recursion depth depending on n.
    assigned={}
    used=set()
    depth=0
    pos=[0]*len(order)
    while depth>=0 and depth<len(order):
        u=order[depth]
        group=groups[a[u]]
        if u in assigned:
            used.remove(assigned.pop(u))
        while pos[depth]<len(group):
            v=group[pos[depth]]
            pos[depth]+=1
            if v not in used and all((p in A[u])==(q in B[v]) for p,q in assigned.items()):
                assigned[u]=v
                used.add(v)
                depth+=1
                break
        else:
            pos[depth]=0
            depth-=1
    return depth==len(order)

def audit(F):
    tie=same=terminal=clause_only=0
    d=degrees(F)
    for x in d:
        A,B=restrict(F,x),restrict(F,-x)
        if len(A)==len(B) and A and () not in A and B and () not in B:
            clause_only+=1
        if len(A)==len(B) and sorted(degrees(A).values())==sorted(degrees(B).values()):
            if not A or () in A or not B or () in B:
                terminal+=1
                continue
            tie+=1
            same+=iso(A,B)
    return tie,same,terminal,clause_only

def formula(n,rng):
    # Draw independently with replacement. Duplicate clauses are then
    # collapsed, just as under subsumption semantics.
    return {tuple(sorted(v if rng.getrandbits(1) else -v
                         for v in rng.sample(range(1,n+1),3)))
            for _ in range(5*n)}

def sample(n,rep):
    rng=random.Random(1372483+1000003*n+rep)
    F=saturate(formula(n,rng))
    budget=n//10
    depths={0,budget//2,budget}
    result=[]
    for j in range(budget+1):
        d=degrees(F)
        if 2*len(d)<n or not connected(F):
            break
        if j in depths:
            result.append((j,len(d),*audit(F)))
        if j<budget:
            F=restrict(F,-min(d,key=lambda x:(-d[x],x)))
    return result

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--sizes",nargs="+",type=int,default=[16,32,64,128])
    parser.add_argument("--trials",type=int,default=24)
    args=parser.parse_args()
    A={(1,-2),(-1,3),(-3,2)}
    A={tuple(sorted(c)) for c in A}
    f={1:-7,2:4,3:-9}
    def relabel(c):
        return tuple(sorted(f[abs(x)]*(1 if x>0 else -1) for x in c))
    assert iso(A,{relabel(c) for c in A})
    assert not iso(A,{(-1,2),(-2,3),(-3,1,2)})
    assert saturate({(1,),(-1,2),(-2,)})=={()}
    assert saturate({(1,2),(1,2,3)})==set()
    for n in args.sizes:
        rows=[(rep,*x) for rep in range(args.trials) for x in sample(n,rep)]
        print(json.dumps({"n":n,"trials":args.trials,"rows":rows},separators=(",",":")),flush=True)

if __name__=="__main__":
    main()
