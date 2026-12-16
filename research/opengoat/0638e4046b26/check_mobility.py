"""Independent finite checks for the mobile-defect argument. Python 3."""
from collections import Counter, defaultdict
from itertools import combinations, product


def edge(x, y):
    assert x != y
    return (x, y) if x < y else (y, x)


def components(vertices, edges):
    adj = defaultdict(set)
    unseen = set(vertices)
    for x, y in edges:
        assert x in unseen and y in unseen
        adj[x].add(y)
        adj[y].add(x)
    while unseen:
        root = min(unseen)
        found, queue = {root}, [root]
        for x in queue:
            for y in adj[x] - found:
                found.add(y)
                queue.append(y)
        unseen -= found
        yield frozenset(found)


def connected(vertices, edges):
    return next(components(vertices, edges)) == vertices


def blocks(vertices, edges):
    assert connected(vertices, edges)
    bridges = {e for e in edges if not connected(vertices, edges - {e})}
    for h in components(vertices, edges - bridges):
        yield h, frozenset(e for e in edges if set(e) <= h)


def centroid_check(n, graph, d, removed):
    vertices = frozenset(range(n))
    edges = graph - removed
    if not connected(vertices, edges):
        return
    q = len(removed)
    candidates = []
    for h, eh in blocks(vertices, edges):
        rest = vertices - h
        arms = list(components(rest, {e for e in edges if set(e) <= rest}))
        if any(2*len(arm) > n for arm in arms):
            continue
        candidates.append(h)
        counts = [sum(len(set(e) & arm) == 1 for e in removed) for arm in arms]
        assert len(arms) <= 3*len(h) and sum(counts) <= 2*q
        for arm, count in zip(arms, counts):
            assert sum(len(set(e) & arm) == 1 for e in edges) == 1
            assert len(arm) <= d*(1 + count)
        assert n <= len(h) + d*(3*len(h)+2*q)
        if 6*d*d*(q+1) < n:
            assert len(h) > d*(q+1)
        if eh:
            yield h, eh
    assert candidates


def route(vertices, edges, demand, root, fixed):
    """Solve off-root equations by a spanning tree avoiding frozen edges."""
    adj = defaultdict(list)
    for e in sorted(edges - fixed.keys()):
        x, y = e
        adj[x].append(y)
        adj[y].append(x)
    order, parent = [root], {root: None}
    for x in order:
        for y in adj[x]:
            if y not in parent:
                order.append(y)
                parent[y] = x
    values = {e: fixed.get(e, 0) for e in edges}
    residual = demand.copy()
    for (x, y), bit in values.items():
        residual[x] ^= bit
        residual[y] ^= bit
    for v in reversed(order[1:]):
        p = parent[v]
        values[edge(v, p)] ^= residual[v]
        residual[p] ^= residual[v]
        residual[v] = 0
    assert all(not residual[v] for v in vertices if v != root)
    assert all(values[e] == t for e, t in fixed.items())
    return values


def word(t):
    return (t,t,t,1-t,1-t,1-t,1-t)


def vertex_clauses(star, a):
    """Record each parity clause by its forbidden tuple of port values."""
    return [bits for bits in product(range(2), repeat=len(star))
            if sum(bits) % 2 != a]


def failed(vertices, stars, demand, values):
    out = []
    for v in vertices:
        bits = tuple(values[e] for e in stars[v])
        if sum(bits) % 2 != demand[v]:
            out.append((v, bits))
    return out


def check_piece(vertices, edges, stats):
    stars = {v: sorted(e for e in edges if v in e) for v in vertices}
    assert all(2 <= len(star) <= 3 for star in stars.values())
    assert all(connected(vertices, edges-{e}) for e in edges)
    for v, star in stars.items():
        assert connected(vertices-{v}, edges-set(star))
    odd_sets = ([a for k in range(1, len(vertices)+1, 2)
                 for a in combinations(sorted(vertices), k)]
                if len(vertices) <= 5 else [(min(vertices),), (max(vertices),)])
    for odd in odd_sets:
        charge = {v: int(v in odd) for v in vertices}
        for v, star in stars.items():
            for wrong in vertex_clauses(star, charge[v]):
                fixed = dict(zip(star, wrong))
                # Solve on the other vertices with the prescribed tuple frozen.
                want = charge.copy()
                want[v] ^= 1
                bits = route(vertices, edges, want, min(vertices-{v}), fixed)
                assert failed(vertices, stars, charge, bits) == [(v, wrong)]
                stats["individual vertex clauses"] += 1
        for e in edges:
            for root in vertices:
                words = []
                for t in (0, 1):
                    bits = route(vertices, edges, charge, root, {e: t})
                    wrong = failed(vertices, stars, charge, bits)
                    assert len(wrong) == 1 and wrong[0][0] == root
                    words.append(word(bits[e]))
                    stats["prescribed pivot labels"] += 1
                assert all(x != y for x, y in zip(*words))
    stats["labelled pieces"] += 1


def examples():
    complete = set(combinations(range(4), 2))
    yield 4, complete
    yield 6, {(x, y) for x in range(3) for y in range(3, 6)}
    for side in (3, 4, 5):
        cycle = {edge(i, (i+1) % side) for i in range(side)}
        prism = cycle | {(x+side, y+side) for x, y in cycle}
        yield 2*side, prism | {(x, x+side) for x in range(side)}
    outer = {edge(i, (i+1) % 5) for i in range(5)}
    inner = {edge(5+i, 5+(i+2) % 5) for i in range(5)}
    yield 10, outer | inner | {(i, i+5) for i in range(5)}
    # Two subdivided copies of K4 joined by an initial bridge.
    half = (complete - {(0,1)}) | {(0,4),(1,4)}
    yield 10, half | {(x+5,y+5) for x,y in half} | {(4,9)}


def inverse_expansion(n, graph):
    d = 1
    for m in range(1, n//2 + 1):
        for part in combinations(range(n), m):
            boundary = sum((x in part) != (y in part) for x,y in graph)
            d = max(d, (m+boundary-1)//boundary)
    return d


def check_collisions(k):
    graph = set(combinations(range(4), 2))
    gadgets = []
    queries = []
    for i, (x, y) in enumerate(sorted(graph)[:k]):
        p,q,a,b,c,d = range(4+6*i, 10+6*i)
        gadgets.append((p,q,a,b,c,d))
        graph.remove((x,y))
        graph.update({(x,p),(p,q),(y,q),(p,a),(q,b),
                      (a,c),(c,d),(b,d),(a,d),(b,c)})
        queries.extend([(a,d), (b,c), (p,a)])
    vertices = frozenset(range(4+6*k))
    assert all(sum(x in e for e in graph) == 3 for x in vertices)
    # Verify that each query lies inside the unique largest block.
    rest = graph.copy()
    for e in queries:
        parts = sorted(blocks(vertices, rest), key=lambda h: -len(h[0]))
        assert len(parts) == 1 or len(parts[0][0]) > len(parts[1][0])
        assert e in parts[0][1]
        rest.remove(e)
    h, eh = max(blocks(vertices, rest), key=lambda part: len(part[0]))
    assert len(h) == 4+2*k
    hist = Counter()
    # Make the omitted charges nonconstant. Adjust vertex 0 for odd total.
    loads = {v: int(v % 5 in (1, 2)) for v in vertices}
    loads[0] ^= (1 + sum(loads.values())) % 2
    for answers in product(range(2), repeat=len(queries)):
        values = dict(zip(queries, answers))
        for p,q,a,b,c,d in gadgets:
            values[a,c] = loads[a] ^ values[a,d] ^ values[p,a]
            values[c,d] = loads[c] ^ values[a,c] ^ values[b,c]
            values[b,d] = loads[d] ^ values[a,d] ^ values[c,d]
            values[q,b] = loads[b] ^ values[b,c] ^ values[b,d]
            assert values[q,b] == (values[p,a] ^ loads[a] ^ loads[b]
                                   ^ loads[c] ^ loads[d])
        assert set(values) == graph-eh
        adjusted = loads.copy()
        for (x,y), bit in values.items():
            adjusted[x] ^= bit
            adjusted[y] ^= bit
        assert all(not adjusted[v] for v in vertices-h)
        assert sum(adjusted[v] for v in h) % 2 == 1
        hist[tuple(adjusted[v] for v in sorted(h))] += 1
    assert len(hist) == 2**k and set(hist.values()) == {4**k}
    print(k, "diamonds,", 8**k, "histories,", len(hist),
          "labelled projections, multiplicity", 4**k)


if __name__ == "__main__":
    stats = Counter()
    for n, graph in examples():
        assert all(sum(x in e for e in graph) == 3 for x in range(n))
        d = inverse_expansion(n, graph)
        pieces = set()
        for size in range(3):
            for deletion in combinations(sorted(graph), size):
                pieces.update(centroid_check(n, graph, d, frozenset(deletion)))
                stats["deletion sets"] += 1
        for vertices, edges in pieces:
            check_piece(vertices, edges, stats)
    for key in sorted(stats):
        print(key, stats[key])
    for k in range(1, 5):
        check_collisions(k)
