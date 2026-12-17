"""Independent finite checks of the rim-exchange proof. Python 3.10+."""
from itertools import combinations, product
from collections import Counter


def edge(x, y):
    return min(x, y), max(x, y)


def choices(vertices, edges):
    """Enumerate all perfect matchings using edges of unit length."""
    if not vertices:
        yield frozenset()
        return
    x = min(vertices)
    for y in vertices - {x}:
        e = edge(x, y)
        if edges.get(e) == 1:
            for tail in choices(vertices - {x, y}, edges):
                yield tail | {e}


def legal(r, m, edges, matching):
    """Is the complement one cycle with antipodal mates in expanded lengths?"""
    adj = {v: set() for v in range(2*r)}
    for a, b in edges.keys() - matching:
        adj[a].add(b)
        adj[b].add(a)
    pos = {}
    prev, v, length = -1, 0, 0
    while v not in pos:
        pos[v] = length
        nxt = min(adj[v] - {prev})
        length += edges[edge(v, nxt)]
        prev, v = v, nxt
    return (len(pos) == 2*r and v == 0 and length == 2*m
            and all(abs(pos[u]-pos[v]) == m for u, v in matching))


def core_checks():
    cases, switches = Counter(), Counter()
    for r in range(2, 7):
        original = {edge(i, i+r) for i in range(r)}
        for m in range(max(r, 5), 14):
            for cuts in combinations(range(1, m), r-1):
                a = (0,) + cuts + (m,)
                gaps = [b-c for c, b in zip(a, a[1:])]
                edges = {edge(i, (i+1) % (2*r)): gaps[i % r] for i in range(2*r)}
                edges.update({e: 1 for e in original})
                cases[r] += 1
                assert legal(r, m, edges, original)
                for other in choices(set(range(2*r)), edges):
                    if other == original or not legal(r, m, edges, other):
                        continue
                    switches[r] += 1
                    assert r in (2, 3) and len(original & other) == r-2
                    shared = edges.keys() - original - other
                    # The common rim paths have equal expanded length m-1.
                    todo = set(shared)
                    obtained = []
                    while todo:
                        e = todo.pop()
                        vertices = set(e)
                        total = edges[e]
                        while attached := [d for d in todo if vertices.intersection(d)]:
                            d = attached[0]
                            todo.remove(d)
                            vertices.update(d)
                            total += edges[d]
                        assert len(vertices) == r
                        obtained.append(total)
                    assert obtained == [m-1, m-1]
    print("r / ordered gap vectors / alternative rims")
    for r in sorted(cases):
        print(r, cases[r], switches[r])


def words():
    count = totals = 0
    for m in range(5, 14):
        rev = [int(format(p, "0%db" % m)[::-1], 2) for p in range(1 << m)]
        # Free positions are both endpoints, and possibly the midpoint.
        masks = [(0, m-1)]
        if m % 2:
            masks.append((0, m//2, m-1))
        for indices in masks:
            toggles = [sum(b << j for b, j in zip(z, indices))
                       for z in product(range(2), repeat=len(indices))]

            def families(a, b):
                return {min((a ^ z, b ^ z), (rev[a ^ z], rev[b ^ z])) for z in toggles}

            for p in range(1 << m):
                for i in range(m):
                    q = p ^ (1 << i)
                    if (p ^ rev[q]).bit_count() != 1:
                        continue
                    assert rev[p] == p or rev[q] == q
                    assert families(p, q) == families(p, rev[q])
                    count += 1
                    totals += len(toggles)
    print("path pairs with masks / individual toggle choices", count, totals)


def pending():
    # The unpaired positive decoration can shorten to a binary clause.
    # Check with and without every proper subsumption at the one-pin stage.
    lines = ((1,4,5), (1,6,7), (2,4,6), (2,5,7), (3,4,7), (3,5,6))
    f = {frozenset(s*v for v in line) for s in (-1, 1) for line in lines}
    f.add(frozenset((1,2,4)))
    for port in (1, 2):
        for bit in (0, 1):
            t = port if bit else -port
            raw = {c - {-t} for c in f if t not in c}
            minimal = {c for c in raw if not any(d < c for d in raw)}
            for state in (raw, minimal):
                assert sum(len(c) == 2 for c in state) == 3-bit
                assert set().union(*state) == {s*x for s in (-1,1)
                                               for x in range(1,8) if x != port}
                variables = sorted(set(range(1,8)) - {port})
                possible = set()
                for w in product((0,1), repeat=6):
                    model = {v if a else -v for v, a in zip(variables, w)}
                    if all(c & model for c in state):
                        possible.add(int(3-port in model))
                assert possible == {bit}
    print("pending port cases checked in both orders")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    pending()
    core_checks()
    words()
