"""Exact combinatorial exclusion: five vertices of degree 14, remaining deficits 2,2,2,1,1."""
from itertools import combinations as C, permutations
from collections import Counter
H=tuple(range(5)); L=tuple(range(5)); cap=[2,2,2,3,3]; pairs=list(C(H,2)); small=list(C(L,2)); HHH=list(C(H,3)); LLL=list(C(L,3))
index={T:i for i,T in enumerate(HHH)}
actions=[[1<<index[tuple(sorted(p[i] for i in t))] for t in HHH] for p in permutations(H)]
jl={T:i for i,T in enumerate(LLL)}
la=[[1<<jl[tuple(sorted(p[i] for i in t))] for t in LLL] for p in permutations(L) if all(cap[p[i]]==cap[i] for i in L)]
ncase=Counter()
def canonical(S):
    mask=sum(1<<index[t] for t in S)
    ii=[index[t] for t in S]
    return all(sum(p[i] for i in ii)>=mask for p in actions)
def search(F,G):
    if any(all(t in F for t in C(q,3)) for q in C(H,4)): return False
    quotas=[5*cap[x]-(10+cap[x])+sum(x in t for t in G) for x in L]
    if min(quotas)<0:return False
    missing={e:1+sum(set(e)<=set(t) for t in F) for e in pairs}
    E=sorted((e for e in pairs if missing[e]),key=lambda e:(-missing[e],e))
    div={e:() for e in pairs}
    def finish():
        cand=[]
        for h in H:
            deg=[cap[x]-sum(x in div[e] for e in E if h in e) for x in L]
            if min(deg)<0:return False
            A=[set(S) for S in C(small,sum(deg)//2)
               if [sum(x in e for e in S) for x in L]==deg
               and all(t in G or any(e in S for e in C(t,2)) for t in LLL)]
            if not A:return False
            cand.append(A)
        def last(i,sets):
            if i==len(H): return True
            return any(all(all(x in div[(j,i)] or y in div[(j,i)] or (x,y) in s or (x,y) in sets[j]
                                   for x,y in small) for j in range(i)) and last(i+1,sets+[s]) for s in cand[i])
        return last(0,[])
    by_vertex=[[0]*len(L) for _ in H]
    def labels(i,remain):
        if i==len(E):
            assert not any(remain)
            if any(set().union(*(div[e] for e in C(t,2)))!=set(L) for t in F):return False
            ncase['labellings']+=1
            return finish()
        e=E[i]
        u,v=e
        for s in C([x for x in L if remain[x] and max(by_vertex[u][x],by_vertex[v][x])<cap[x]],missing[e]):
            div[e]=s
            for x in s:
                by_vertex[u][x]+=1
                by_vertex[v][x]+=1
            prefix=set(E[:i+1])
            maybe = all(len(set().union(*(div[e0] for e0 in C(t,2) if e0 in prefix)))+sum(missing[e0] for e0 in C(t,2) if e0 not in prefix)>=len(L) for t in F)
            if maybe:
                for u0,v0 in E[:i+1]:
                    ee=(u0,v0)
                    t=set(div[ee])
                    if any(2*cap[x]-by_vertex[u0][x]-by_vertex[v0][x]<len(L)-len(t)-1 for x in L if x not in t):
                        maybe=False
                        break
            rr=[w-(x in s) for x,w in enumerate(remain)]
            if maybe and max(rr)<=len(E)-i-1 and labels(i+1,rr):return True
            for x in s:
                by_vertex[u][x]-=1
                by_vertex[v][x]-=1
        div[e]=()
        return False
    return labels(0,quotas)
import sys
for D in map(int, sys.argv[1:] or range(4,11)):
    gs=[]
    for G in C(LLL,D):
        if any(not any(t in G for t in C(q,3)) for q in C(L,4)):continue
        ii=[jl[t] for t in G]; mask=sum(1<<j for j in ii)
        if all(sum(a[j] for j in ii)>=mask for a in la):gs.append(set(G))
    before=ncase['labellings']; reps=0
    for missing in C(HHH,D-4):
        if canonical(missing):
            reps+=1
            for G in gs:
                if search(set(missing),G):
                    print("COUNTEREXAMPLE TO EXCLUSION",D,missing,G,flush=True)
                    raise SystemExit(1)
    print(D,reps,len(gs),ncase['labellings']-before,flush=True)
