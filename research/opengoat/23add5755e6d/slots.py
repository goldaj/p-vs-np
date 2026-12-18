"""Full two-slot certificate for a FIXED ten-rectangle prefix.
No generated proof is claimed for arbitrary prefixes.
"""
from collections import deque
def slot_certificate(masks, boxlist, ncol=30, shared=frozenset({28})):
    nr=len(masks)
    z=lambda i,j: not (masks[i]>>j&1)
    rv=[sum(i in R for R,C in boxlist) for i in range(nr)]
    cv=[sum(j in C for R,C in boxlist) for j in range(ncol)]
    nodes=[(i,j,0) for i in range(nr) for j in range(ncol)
           if z(i,j) and all(i not in R or j not in C for R,C in boxlist)]
    nodes += [(i,None,t) for i in range(nr) for t in (0,1) if rv[i]+t<3]
    nodes += [(None,j,t) for j in range(ncol) for t in (0,1) if cv[j]+t<(4 if j in shared else 3)]
    def conflict(a,b):
        i,j,_=a; u,v,_=b
        return (a[:2]==b[:2] or (i is not None and v is not None and not z(i,v))
                or (u is not None and j is not None and not z(u,j)))
    neigh=[[] for _ in nodes]
    for i,a in enumerate(nodes):
        for j in range(i):
            if conflict(a,nodes[j]):
                neigh[i].append(j);neigh[j].append(i)
    parity=[-1]*len(nodes); components=[]
    for i in range(len(nodes)):
        if parity[i]>=0:continue
        pos=parity[i]=0; todo=deque([i]); parents={i:None}
        while todo:
            u=todo.popleft()
            for v in neigh[u]:
                if parity[v]<0:
                    parity[v]=1^parity[u];todo.append(v);parents[v]=u
                elif parity[u]==parity[v]:
                    def trail(k):
                        out=[]
                        while k is not None:out.append(k);k=parents[k]
                        return out
                    A,B=trail(u),trail(v)
                    while len(A)>1 and len(B)>1 and A[-2]==B[-2]:A.pop();B.pop()
                    cycle=A+list(reversed(B[:-1]))
                    assert len(cycle)%2 and all(conflict(nodes[a],nodes[b]) for a,b in zip(cycle,cycle[1:]+cycle[:1]))
                    return {"odd_cycle":[nodes[j] for j in cycle]}
        components.append(list(parents))
    allmask=(1<<len(components))-1
    # Bitmasks of component orientations ruled out by each anchor and slot.
    anchors=[(i,j) for i in range(nr) for j in range(ncol) if z(i,j)]
    table=[]
    for a,b in anchors:
        bans=[0,0]
        for c,seq in enumerate(components):
            for i in seq:
                x,y,_=nodes[i]
                if (y is not None and not z(a,y)) or (x is not None and not z(x,b)):
                    bans[parity[i]]|=1<<c
        table.append(tuple(bans))
    for k,(b0,b1) in enumerate(table):
        if b0&b1:continue
        for l,(c0,c1) in enumerate(table):
            # For slot 1, invert the forbidden-orientation bit labels.
            f0=b0|c1;f1=b1|c0
            if f0&f1:continue
            bits=f0&allmask
            colors=[-1]*len(nodes)
            for c,seq in enumerate(components):
                for i in seq: colors[i]=parity[i]^((bits>>c)&1)
            for i,n in enumerate(nodes):
                a,b=anchors[(k,l)[colors[i]]];x,y,_=n
                assert (y is None or z(a,y)) and (x is None or z(x,b))
                assert all(colors[j]!=colors[i] for j in neigh[i])
            return {"anchors":[anchors[k],anchors[l]],"nodes":nodes,"colors":colors}
    return {"all_anchor_pairs_conflict":len(anchors)**2,"component_count":len(components)}

if __name__=="__main__":
    # On a 2×2 zero matrix, both distinct copies of each outstanding row/column
    # are forced into different slots, but can otherwise coexist.
    a=slot_certificate([0,0],[],2,set())
    assert "anchors" in a
    # No zeros means no possible literal anchor.
    b=slot_certificate([3,3],[],2,set())
    assert "odd_cycle" in b or b["all_anchor_pairs_conflict"]==0
    print("slot tests passed")
