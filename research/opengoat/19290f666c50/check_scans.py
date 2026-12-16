"""Independent finite checks of literal row and reversed column scans."""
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


def schedule(n,r,a):
    if r == 3:
        # A separate finite witness for small examples only.
        q = len(a)
        return [a[i] for i in (*range(4,q-6),q-5,q-4,q-6,q-1,q-3,q-2,0,1,2,3)]

    def key(p):
        i,j = p
        if 1 <= i < n-2 and 2 <= j < n-1 and i <= j:
            return 0,i+j,i
        return 1,(i-2)%n,(j-(n-2))%n
    return sorted(a,key=key)


def prefix_costs(s,a,b):
    done = set()
    for k in range(len(s)+1):
        yield sum((x in done)!=(y in done) for line in (a,b)
                  for x,y in zip(line,line[1:]))
        if k < len(s):
            done.add(s[k])


def check():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    count = prefixes = 0
    for r in range(3,13):
        for n in (2*r,2*r+1,3*r+2):
            a,b = scans(n,r)
            s = schedule(n,r,a)
            assert sorted(s) == a
            profile = list(prefix_costs(s,a,b))
            assert profile == list(prefix_costs(s,a,b[::-1]))
            assert max(profile) == 4*r-6
            assert profile[0] == profile[-1] == 0
            prefixes += len(profile)
            count += 1
            if r <= 4 and n <= 2*r+1:
                cap = 4*r-7
                num = count_reachable(index_edges(a,b),cap)
                print("side",n,"width",r,"cap",cap,"reachable",num,"full absent")
    print("Schedules:",count,"prefixes:",prefixes)


if __name__ == '__main__':
    check()
