"""Small independent checks for signed reuse and graph isomorphism.

Only the Python standard library is needed. Vertex names in the forward
test are zero-based. The reverse test uses signed, one-based literals.
"""
from itertools import combinations, permutations, product


def graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        yield frozenset(e for i, e in enumerate(edges) if mask >> i & 1)


def supports(n, graph, strict):
    # First add an isolated vertex n, then take the cone with apex n+1.
    cone = graph.union((u, n+1) for u in range(n+1))
    return frozenset(e + (n+2,) if strict else e for e in cone)


def rename(edges, p):
    return frozenset(tuple(sorted(p[v] for v in edge)) for edge in edges)


def recover(n, witness):
    # Fix common triple vertex, then universal apex, then isolate.
    # At each stage the transposition is an automorphism of the target
    # after removing the markers fixed in the preceding stages.
    p = list(witness)
    for marker in reversed(range(n, len(p))):
        i = p.index(marker)
        p[i], p[marker] = p[marker], p[i]
    return p[:n]


def forward(n, strict):
    k = n + 2 + int(strict)
    inverse = {supports(n, g, strict): g for g in graphs(n)}
    assert len(inverse) == 1 << (n * (n-1) // 2)
    trials = witnesses = 0
    for family, graph in inverse.items():
        # Both opposite monochromatic clauses are present on every support.
        # Check all sign masks before combining with any variable permutation.
        good = []
        for mask in range(1 << k):
            if all(len({mask >> x & 1 for x in edge}) == 1 for edge in family):
                good.append(mask)
        assert good == [0, (1 << k) - 1]
        for perm in permutations(range(k)):
            trials += 1
            target = inverse.get(rename(family, perm))
            if target is not None:
                mapping = recover(n, perm)
                assert sorted(mapping) == list(range(n))
                assert rename(graph, mapping) == target
                witnesses += len(good)
        # Every relabelling of the original graph extends without any flips.
        for perm in permutations(range(n)):
            extended = perm + tuple(range(n, k))
            assert rename(family, extended) == supports(n, rename(graph, perm), strict)
    return trials, witnesses


def incidence(n, clauses):
    """Build the uncolored graph with one or two new leaves per vertex."""
    adj = {}

    def link(a, b):
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)

    for x in range(1, n+1):
        link(x, -x)
    for c in clauses:
        for lit in c:
            link(c, lit)
    for vertex in list(adj):
        for i in range(1 if isinstance(vertex, int) else 2):
            link(vertex, (vertex, i))
    return adj


def read_graph(adj):
    # Use only degrees and adjacency to recover the literal and clause types.
    base = {v for v in adj if len(adj[v]) >= 2}
    leaves = {v: len(adj[v] - base) for v in base}
    literals = {v for v in base if leaves[v] == 1}
    clauses = {v for v in base if leaves[v] == 2}
    assert literals | clauses == base
    assert all(len(adj[v] & literals) == 1 for v in literals)
    return literals, clauses


def reverse_check():
    source = {frozenset(c) for c in [(1, 2), (-1, 3), (-2, -3), (1, -2, 3)]}
    one = incidence(3, source)
    literals, clauses = read_graph(one)
    assert clauses == source
    count = 0
    for perm in permutations((1, 2, 3)):
        for signs in product((1, -1), repeat=3):
            phi = {}
            for i, (v, s) in enumerate(zip(perm, signs), 1):
                phi[i], phi[-i] = s*v, -s*v
            for c in source:
                phi[c] = frozenset(phi[v] for v in c)
            for leaf in one.keys() - (literals | clauses):
                v, i = leaf
                # Also interchange the two clause leaves.
                phi[leaf] = (phi[v], 1-i if v in clauses else i)
            target = {phi[c] for c in source}
            two = incidence(3, target)
            assert set(phi.values()) == set(two) and len(one) == len(two)
            assert all({phi[w] for w in one[v]} == two[phi[v]] for v in one)
            lits2, cls2 = read_graph(two)
            assert {phi[v] for v in literals} == lits2
            assert {phi[c] for c in clauses} == cls2
            for v in literals:
                assert two[phi[v]] & lits2 == {phi[-v]}
            for c in clauses:
                assert two[phi[c]] & lits2 == {phi[v] for v in one[c] & literals}
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    for strict_width in (False, True):
        tally = [forward(n, strict_width) for n in range(5)]
        print("width", 2 + int(strict_width), "permutations and signed witnesses", tally)
        print("totals", tuple(map(sum, zip(*tally))))
    print("mixed-width signed maps", reverse_check())
