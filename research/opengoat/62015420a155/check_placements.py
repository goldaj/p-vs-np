"""Finite checks for the common-host bound. Standard Python 3, no graph library."""
from collections import Counter
from itertools import combinations
from math import isqrt


def edge(x, y):
    assert x != y
    return (x, y) if x < y else (y, x)


def adjacency(edges, vertices=()):
    adj = {v: set() for v in vertices}
    for x, y in edges:
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set()).add(x)
    return adj


def reached(adj, start):
    stack = [start]
    seen = {start}
    while stack:
        x = stack.pop()
        for y in adj[x] - seen:
            stack.append(y)
            seen.add(y)
    return seen


def components(adj):
    left = set(adj)
    while left:
        part = reached(adj, min(left))
        yield part
        left -= part


def induced(edges, vertices):
    return frozenset((x, y) for x, y in edges if x in vertices and y in vertices)


def largest_blocks(n, edges, stats):
    """Include disconnected deletions and every tied maximum."""
    blocks = set()
    for k in range(isqrt(n) + 1):
        for removed in combinations(sorted(edges), k):
            stats["cuts"] += 1
            rest = edges.difference(removed)
            stats["disconnected"] += len(reached(adjacency(rest, range(n)), 0)) < n
            # An edge is retained precisely when its endpoints remain connected without it.
            cyclic = {e for e in rest if e[1] in reached(adjacency(rest - {e}, range(n)), e[0])}
            parts = list(components(adjacency(cyclic, range(n))))
            size = max(map(len, parts))
            if size == 1:  # no block of minimum degree two in this deletion
                stats["trivial"] += 1
                continue
            for part in parts:
                if len(part) == size:
                    blocks.add(induced(cyclic, part))
    return sorted(blocks, key=lambda x: (len(x), sorted(x)))


def embeddings(H, G):
    """All injections taking edges to edges. Extra target adjacencies are allowed."""
    h, g = adjacency(H), adjacency(G)
    order = []
    remaining = set(h)
    while remaining:
        x = max(remaining, key=lambda v: (len(h[v].intersection(order)), len(h[v]), -v))
        order.append(x)
        remaining.remove(x)
    assigned = {}
    prior = {x: h[x].intersection(order[:i]) for i, x in enumerate(order)}

    def visit(i):
        if i == len(order):
            yield dict(assigned)
            return
        x = order[i]
        options = set(g).difference(assigned.values())
        for y in prior[x]:
            options.intersection_update(g[assigned[y]])
        for v in sorted(options):
            assigned[x] = v
            yield from visit(i + 1)
            del assigned[x]

    return list(visit(0))


def chain_partition(L):
    """Start at a fork when possible, then take the remaining cycle components."""
    adj = adjacency(L)
    spare = set(L)
    chains = []
    forks = sorted(v for v in adj if len(adj[v]) == 3)

    def follow(x, y):
        path = []
        while edge(x, y) in spare:
            e = edge(x, y)
            spare.remove(e)
            path.append(e)
            if len(adj[y]) == 3:
                break
            x, y = y, next(iter(adj[y] - {x}))
        assert path
        chains.append(path)

    for x in forks:
        for y in sorted(adj[x]):
            if edge(x, y) in spare:
                follow(x, y)
    z = 0
    while spare:
        follow(*min(spare))
        z += 1
    assert 2 * len(chains) == 3 * len(forks) + 2 * z
    assert sum(map(len, chains)) == len(L)
    return chains, len(forks), z


def audit_family(H, G, maps, stats):
    h = adjacency(H)
    X = set(h)
    A = {v for v in X if any(f[v] != v for f in maps)}
    assert A < X and min(map(len, h.values())) >= 2
    if not A:
        assert len(maps) == 1
        return
    B = set().union(*(set(f.values()) for f in maps)) - X
    W = set().union(*(h[v] for v in A)) - A
    L = induced(G, A | B | W)
    host = adjacency(L, A | B | W)
    assert min(map(len, host.values())) >= 2
    assert all(len(host[v]) >= len(h[v]) for v in A)
    chains, t, z = chain_partition(L)
    J = {e for e in H if A.intersection(e)}
    j = adjacency(J)
    assert set(j) == A | W
    roots = 0
    for part in components(j):
        assert W & part
        leaves = {v for v in part if len(j[v]) == 1}
        assert leaves <= W
        roots += not leaves
    assert roots <= t + z
    assert sum(len(s) == 3 for s in j.values()) <= t
    codes, by_image = {}, Counter()
    for f in maps:
        image = frozenset(edge(f[x], f[y]) for x, y in J)
        assert image <= L and len(image) == len(J)
        actual = adjacency(image, host)
        for v in host:
            if len(host[v]) == 2:
                target = len(j[v]) % 2 if v in W else 0
                assert len(actual[v]) % 2 == target
        code = tuple(path[0] in image for path in chains)
        assert codes.setdefault(code, image) == image
        by_image[image] += 1
    assert len(codes) == len(by_image) <= 2 ** len(chains)
    assert max(by_image.values()) <= 6 ** roots * 2 ** t
    assert len(maps) <= 2 ** (6 * t + 4 * z)
    stats["families_with_moves"] += 1
    stats["multiple_images"] += len(by_image) > 1
    stats["automorphisms"] += max(by_image.values()) > 1
    stats["cycle_only_component"] += z > 0
    stats["forks"] += t > 0
    stats["longest_chain"] = max(stats["longest_chain"], max(map(len, chains)))


def run(n, chords):
    edges = frozenset([edge(i, (i + 1) % n) for i in range(n)] +
                      [edge(i, j) for i, j in chords])
    assert len(edges) == 3 * n // 2 and all(len(s) == 3 for s in adjacency(edges).values())
    stats = Counter()
    for H in largest_blocks(n, edges, stats):
        stats["blocks"] += 1
        maps = embeddings(H, edges)
        assert any(all(x == y for x, y in f.items()) for f in maps)
        stats["maps"] += len(maps)
        fixed = {x for x in maps[0] if all(f[x] == x for f in maps)}
        if fixed:
            stats["all_maps_tested"] += 1
            audit_family(H, edges, maps, stats)
        else:
            # Small symmetric hosts can violate the large fixed-set premise.
            # Test every one-point stabilizer separately in that case.
            for x in sorted(maps[0]):
                stats["anchored_families"] += 1
                audit_family(H, edges, [f for f in maps if f[x] == x], stats)
    print(n, dict(sorted(stats.items())))
    return stats


if __name__ == "__main__":
    total = sum([
        run(8, [(0, 2), (1, 3), (4, 6), (5, 7)]),
        run(10, [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]),
        run(12, [(0, 5), (1, 9), (2, 10), (3, 7), (4, 6), (8, 11)]),
        run(14, [(0, 3), (1, 10), (2, 7), (4, 11), (5, 9), (6, 12), (8, 13)]),
    ], Counter())
    assert all(total[x] for x in ("all_maps_tested", "anchored_families",
                                   "multiple_images", "automorphisms",
                                   "cycle_only_component", "forks", "disconnected"))
