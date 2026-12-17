from itertools import combinations
E = [[0,1],[0,4],[12,6],[12,9],[1,2],[1,5],[1,7],[2,3],[2,6],[2,8],[3,4],[3,7],[3,9],[4,5],[4,8],[5,10],[5,11],[6,10],[6,11],[7,8],[7,11],[8,10],[9,10],[9,11],[13,0],[13,12],[14,0],[14,12]]
adj = {i:set() for i in range(15)}
for i,j in E:
    adj[i].add(j); adj[j].add(i)
assert max(map(len,adj.values()))==4
assert all(not ({j,k} <= adj[i] and k in adj[j]) for i,j,k in combinations(range(15),3))
order = sorted(adj,key=lambda v:-len(adj[v]))
x = [-1]*15
out = {}
def visit(k):
    if k==len(order):
        pair=x[13],x[14]; out[pair]=out.get(pair,0)+1
        return
    i=order[k]
    for c in range(3):
        if all(x[j]!=c for j in adj[i]):
            x[i]=c; visit(k+1); x[i]=-1
visit(0)
assert out=={(0,0):36,(1,1):36,(2,2):36}
print(out)
