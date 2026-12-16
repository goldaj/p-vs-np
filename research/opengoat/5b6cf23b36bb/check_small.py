from itertools import combinations

def check(n):
    k=n+3
    a,b,c=0,1,2
    pairs=list(combinations(range(3,k),2))
    def swap(i,j):
        p=list(range(k))
        p[i],p[j]=p[j],p[i]
        return p
    def allowed(S,j,extended):
        l=S.bit_count()
        return l==1 or (l==3 and S>>j&1) or (extended and
               (l==0 or (l==2 and S>>j&1)))
    base=[(swap(a,i),j) for i in range(k) for j in range(k)]
    base.extend((swap(b,c),j) for j in range(k))
    edge=[]
    for u,v in pairs:
        p,q=swap(b,u),swap(c,v)
        edge.append(([q[i] for i in p],a))
        p,q=swap(b,v),swap(c,u)
        edge.append(([q[i] for i in p],a))
    def perm(y,p):
        return sum((y>>p[i]&1)<<i for i in range(k))
    candidates=[]
    for x in range(1<<k):
        for y in range(1<<k):
            if all(allowed(x^perm(y,p),j,True) for p,j in base):
                candidates.append((x,y))
    for mask in range(1<<len(pairs)):
        edges=[e for i,e in enumerate(pairs) if mask>>i&1]
        conditions=[edge[i] for i in range(len(edge)) if mask>>(i//2)&1]
        ext=[(x,y) for x,y in candidates
             if all(allowed(x^perm(y,p),j,True) for p,j in conditions)]
        add=[(x,y) for x,y in ext if (x^y).bit_count()%2==0]
        assert add==[(0,0),((1<<k)-1,(1<<k)-1)]
        independent=sum(all(not (t>>(u-3)&1 and t>>(v-3)&1)
                            for u,v in edges) for t in range(1<<n))
        assert len(ext)==4*independent+4*(n+2)+2
    return 1<<len(pairs)
if __name__=="__main__":
    print(sum(check(n) for n in range(1,5)), "undirected loopless graphs")
