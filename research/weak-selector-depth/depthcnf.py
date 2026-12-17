"""Generate exact CNF for bounded-depth binary De Morgan formulas."""
import argparse, itertools
class Encoder:
    def __init__(self,n,depth):
        self.n=n; self.depth=depth; self.cut=1<<depth
        self.N=2*self.cut-1; self.clauses=[]
        self.gate={i:i for i in range(1,self.cut)}
        self.last=self.cut-1
        self.lit={}
        for i in range(self.cut,self.N+1):
            ids=[self.new() for _ in range(2*n)]
            self.lit[i]=ids; self.clauses.append(ids)
            self.clauses += [[-a,-b] for a,b in itertools.combinations(ids,2)]
        self.value={}
        for row in range(1<<n):
            v={i:self.new() for i in range(1,self.N+1)}
            self.value[row]=v
            for i, labels in self.lit.items():
                for j,L in enumerate(labels):
                    a=((row>>(j//2))&1)^(j%2)
                    self.clauses.append([-L,v[i] if a else -v[i]])
            for i,g in self.gate.items():
                a,b,c=v[2*i],v[2*i+1],v[i]
                self.clauses.extend([[-g,-a,-b,c],[-g,a,-c],[-g,b,-c],
                    [g,a,b,-c],[g,-a,c],[g,-b,c]])
    def new(self):
        self.last+=1; return self.last
    def constrain(self,f):
        for row,v in self.value.items():self.clauses.append([v[1] if f(row) else -v[1]])
    def in_order_assignment(self,gates,labels):
        w={}
        for i,id in self.gate.items():w[id]=gates[i]
        for i,ids in self.lit.items():
            for j,id in enumerate(ids):w[id]=j==labels[i]
        for row,v in self.value.items():
            for i in range(self.N,0,-1):
                if i>=self.cut:
                    j=labels[i]; w[v[i]]=bool(((row>>(j//2))&1)^(j%2))
                else:
                    a,b=w[v[2*i]],w[v[2*i+1]]
                    w[v[i]]=(a and b) if gates[i] else (a or b)
        return w
def satisfies(E,w):
    return all(any(w[abs(i)]==(i>0) for i in c) for c in E.clauses)
def fixture():
    E=Encoder(2,2)
    # XOR tree: (x0 AND NOT x1) OR (NOT x0 AND x1)
    w=E.in_order_assignment({1:False,2:True,3:True},{4:0,5:3,6:1,7:2})
    E.constrain(lambda x: x in (1,2))
    assert satisfies(E,w)
    bad=dict(w);bad[E.value[1][1]]=False;assert not satisfies(E,bad)
    E1=Encoder(1,1);E1.constrain(lambda x:x==1)
    outcomes=[]
    for g,l,r in itertools.product((0,1),repeat=3):
        outcomes.append(satisfies(E1,E1.in_order_assignment({1:bool(g)},{2:l,3:r})))
    assert sum(outcomes)==2
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('out');q=a.parse_args()
    fixture()
    G=0x1669
    h=lambda x:((G>>(x&15))^(G>>(x>>4)))&1
    E=Encoder(8,6);E.constrain(h)
    with open(q.out,'w') as f:
        print(f'p cnf {E.last} {len(E.clauses)}',file=f)
        for c in E.clauses:print(*c,0,file=f)
    print(E.last,len(E.clauses),sum(h(x) for x in range(256)))
