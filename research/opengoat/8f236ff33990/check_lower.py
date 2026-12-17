"""Search for a counterexample to the lower bound via all reachable subsets."""
from collections import Counter


def scans(n, r):
    # Generate by adding offsets modulo n. No seam assumptions.
    v = [(i,(i+d)%n) for i in range(n) for d in range(r)]
    a = sorted(v)
    b = sorted(v,key=lambda p:(p[1],p[0]),reverse=True)
    literal = [(i,j) for i in range(n) for j in range(n)
               if j < i+r and (i <= j or n+j < i+r)]
    assert a == literal and len(set(a)) == len(b) == n*r
    return a,b


def index_edges(a,b):
    num = {p:i for i,p in enumerate(a)}
    graph = [Counter() for x in a]
    for scan in (a,b):
        for u,v in zip(scan,scan[1:]):
            i,j = num[u],num[v]
            graph[i][j] += 1
            graph[j][i] += 1
    assert sum(sum(row.values()) for row in graph) == 4*(len(a)-1)
    return graph


def count_reachable(graph, ceiling):
    """Count all subsets reachable from empty without exceeding ceiling."""
    full = (1<<len(graph))-1
    seen = {0}
    todo = [(0,0)]
    deg = [sum(t.values()) for t in graph]
    neighbors = [tuple((1<<j,w) for j,w in t.items()) for t in graph]
    while todo:
        mask,cost = todo.pop()
        assert mask != full
        free = full ^ mask
        while free:
            bit = free & -free
            free ^= bit
            new = mask | bit
            if new in seen:
                continue
            i = bit.bit_length()-1
            nextcost = cost + deg[i] - 2*sum(w for p,w in neighbors[i] if p&mask)
            if nextcost <= ceiling:
                assert nextcost >= 0
                seen.add(new)
                todo.append((new,nextcost))
    return len(seen)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for r, sizes in [(3, range(6, 14)), (4, range(8, 13)), (5, range(10, 12))]:
        for n in sizes:
            a, b = scans(n, r)
            cap = 4*r-7
            g = index_edges(a, b)
            assert g == index_edges(a, list(reversed(b)))
            num = count_reachable(g, cap)
            print("side", n, "width", r, "cap", cap, "reachable", num, "full absent")
