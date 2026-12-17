"""Exact combinatorial exclusion: six vertices of degree 14, four of degree 12."""
from itertools import combinations as C, permutations
from collections import Counter
H=tuple(range(6)); L=tuple(range(4)); pairs=list(C(H,2)); small=list(C(L,2)); HHH=list(C(H,3)); LLL=list(C(L,3))
index={T:i for i,T in enumerate(HHH)}
actions=[[1<<index[tuple(sorted(p[i] for i in t))] for t in HHH] for p in permutations(H)]
ncase=Counter()
def canonical(S):
    mask=sum(1<<index[t] for t in S)
    ii=[index[t] for t in S]
    return all(sum(p[i] for i in ii)>=mask for p in actions)
def search(F,G):
    if any(all(t in F for t in C(q,3)) for q in C(H,4)): return False
    quotas=[sum(x in t for t in G) for x in L]
    missing={e:sum(set(e)<=set(t) for t in F) for e in pairs}
    E=sorted((e for e in pairs if missing[e]),key=lambda e:(-missing[e],e))
    div={e:() for e in pairs}
    def finish():
        cand=[]
        for h in H:
            deg=[2-sum(x in div[e] for e in E if h in e) for x in L]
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
    def labels(i,remain):
        if i==len(E):
            assert not any(remain)
            if any(set().union(*(div[e] for e in C(t,2)))!=set(L) for t in F):return False
            ncase['labellings']+=1
            return finish()
        e=E[i]
        for s in C([x for x in L if remain[x]],missing[e]):
            div[e]=s
            if labels(i+1,[v-(x in s) for x,v in enumerate(remain)]):return True
        div[e]=()
        return False
    return labels(0,quotas)
for D in range(1,5):
    for missing in C(HHH,D):
        if canonical(missing):
            ncase[D]+=1
            assert not search(set(missing),set(LLL[:D])), (D,missing)
print(ncase)
