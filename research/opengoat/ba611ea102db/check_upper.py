"""Search for a prefix violating the literal cyclic-band upper bound."""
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


def schedule(n,r,a):
    def key(p):
        i,j = p
        if 1 <= i < n-2 and 2 <= j < n-1 and i <= j:
            return 0,i+j,i
        return 1,(i-2)%n,(j-(n-2))%n
    return sorted(a,key=key)


def check(n, r):
    rows, cols = scans(n, r)
    order = schedule(n, r, rows)
    assert sorted(order) == rows
    edges = index_edges(rows, cols)
    rank = {p:i for i, p in enumerate(rows)}
    a, peak = 0, 0
    visited = set()
    for k, point in enumerate(order, 1):
        vertex = rank[point]
        for j, count in edges[vertex].items():
            a += -count if j in visited else count
        visited.add(vertex)
        if k in {1, r, 2*r, len(order)//2, len(order)-1, len(order)}:
            exact = sum((rank[x] in visited) != (rank[y] in visited)
                        for s in (rows, cols) for x,y in zip(s, s[1:]))
            assert a == exact
        assert 0 <= a <= 4*r-6, (n, r, k, a)
        peak = max(peak, a)
    assert a == 0 and peak == 4*r-6
    return len(order)+1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    cases = [(n,r) for r in range(4, 33) for n in (2*r, 2*r+1, 2*r+2, 3*r+2, 5*r+1)]
    prefixes = sum(check(n,r) for n,r in cases)
    print("Schedules", len(cases), "prefixes", prefixes)
