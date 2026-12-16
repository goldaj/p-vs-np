"""Exercise the charged-core decoder on scrambled residuals of the decorated K4.

The decoder sees clauses only. The test driver knows the graph and permanent
edge labels, and compares every decoded clause set to direct restriction.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from check_boundary import F, V, chosen, lit, majority, pairs, restrict, variables


def components(hyperedges):
    adj = defaultdict(set)
    for edge in hyperedges:
        for i in edge:
            adj[i].update(edge)
    remaining = set(adj)
    while remaining:
        todo, seen = {min(remaining)}, set()
        while todo:
            u = todo.pop()
            seen.add(u)
            todo.update(adj[u] - seen)
        remaining.difference_update(seen)
        yield frozenset(seen)


def paired_parts(f):
    paired = pairs(f)
    for vs in components(paired):
        yield vs, {p for p in paired if p <= vs}


def intact(f):
    """Recover port identifiers from six paired supports and the extra triple."""
    for vs, paired in paired_parts(f):
        if len(vs) != 7 or len(paired) != 6:
            continue
        occ = Counter(u for p in paired for u in p)
        extras = [c for c in f if len(c) == 3 and variables([c]) <= vs
                  and variables([c]) not in paired]
        if len(extras) == 1:
            ports = {abs(x) for x in extras[0] if occ[abs(x)] == 2}
            assert len(ports) == 2
            yield vs, ports


def recover_core(f):
    """Construct the port incidence graph and delete its bridges."""
    edges = list(intact(f))
    ports = set().union(*(p for _, p in edges))
    owner = {x: j for j, (_, pair) in enumerate(edges) for x in pair}
    links = [{x} for x in ports]
    for c in f:
        # The decoration joins two ports in one block. Only clauses joining
        # different blocks identify ends as incidences at a common vertex.
        ends_in_clause = variables([c]) & ports
        if len({owner[x] for x in ends_in_clause}) >= 2:
            links.append(ends_in_clause)
    classes = list(components(links))
    vertex = {x: j for j, part in enumerate(classes) for x in part}
    ends = [frozenset(vertex[x] for x in p) for _, p in edges]
    assert all(len(e) == 2 for e in ends)
    cyclic = []
    for j, e in enumerate(ends):
        other = ends[:j] + ends[j+1:]
        if any(e <= comp for comp in components(other)):
            cyclic.append(j)
    parts = list(components([ends[j] for j in cyclic]))
    candidates = [[j for j in cyclic if ends[j] <= comp] for comp in parts]
    largest = max(candidates, key=len)
    assert sum(len(c) == len(largest) for c in candidates) == 1
    return frozenset().union(*(edges[j][0] for j in largest))


def propagate(f):
    fixed = set()
    while frozenset() not in f:
        units = {next(iter(c)) for c in f if len(c) == 1}
        if not units:
            break
        if any(-x in units for x in units):
            return frozenset([frozenset()]), fixed
        fixed.update(units)
        f = restrict(f, units)
    return f, fixed


def projected(g, boundary, assignment, projections):
    """Enumerate possible boundary values by branching only as needed for SAT."""
    g, units = propagate(g)
    if frozenset() in g:
        return
    assignment = assignment | units
    if not g:
        # A boundary variable that became unconstrained must be counted both ways.
        missing = boundary - {abs(x) for x in assignment}
        for bits in product((False, True), repeat=len(missing)):
            extra = {lit(i, b) for i, b in zip(sorted(missing), bits)}
            projections.add(frozenset(x for x in assignment | extra if abs(x) in boundary))
        return
    x = abs(next(iter(min(g, key=lambda c: (len(c), sorted(c))))))
    for v in (x, -x):
        projected(restrict(g, {v}), boundary, assignment | {v}, projections)


def decode(f):
    core = recover_core(f)
    exterior = frozenset(c for c in f if not (variables([c]) & core))
    inside = f - exterior
    boundary = variables(inside) - core
    g, fixed = propagate(exterior)
    assert frozenset() not in g
    votes = set()
    for vs, p in paired_parts(g):
        if len(vs) == 6 and len(p) == 3:
            local = frozenset(c for c in g if variables([c]) <= vs)
            votes.update(majority(local) or ())
    g = g | {frozenset([x]) for x in votes}
    projections = set()
    projected(g, boundary, fixed, projections)
    assert len(projections) == 1
    observed = projections.pop()
    assert {abs(x) for x in observed} == boundary
    return core, restrict(inside, observed)


def signed_map(f, perm):
    return frozenset(frozenset(perm[abs(x)] * (1 if x > 0 else -1) for x in c)
                     for c in f)


def variable(e, j):
    return 7*e + j


def block_assignment(e, t):
    return frozenset(variable(e, abs(x)) * (1 if x > 0 else -1) for x in chosen(t))


def graph_formula(edges, charge):
    rows = defaultdict(list)
    formula = set()
    for e, (u, v) in enumerate(edges):
        formula.update(signed_map(F, {j: variable(e, j) for j in V}))
        rows[u].append(variable(e, 1))
        rows[v].append(variable(e, 2))
    for u, ports in rows.items():
        assert len(ports) == 3
        for word in product((0, 1), repeat=3):
            if sum(word) % 2 != charge[u]:
                formula.add(frozenset(lit(x, 1-t) for x, t in zip(ports, word)))
    return frozenset(formula)


def test_cut(rng, edges, charge, drop):
    raw = graph_formula(edges, charge)
    vertex_set = variables(raw)
    active = {variable(e, j) for e in range(len(edges)) if e not in drop for j in V}
    count = 0
    for (a, b), (i, j) in product(product((0, 1), repeat=2), product(V, repeat=2)):
        true = block_assignment(0, a) | block_assignment(1, b)
        if 2 in drop:
            # At vertex 0 two queried edges meet. The remaining edge is a
            # bridge, whose selected bit follows from the vertex equation.
            true |= block_assignment(2, a ^ b ^ charge[0])
        pins = {x for x in true if abs(x) in (variable(0, i), variable(1, j))}
        assert len(pins) == 2
        residual = restrict(raw, pins)
        expected = restrict(raw, true)
        assert variables(expected) == active
        labels = list(vertex_set)
        rng.shuffle(labels)
        perm = {x: y*rng.choice((-1, 1)) for x, y in zip(sorted(vertex_set), labels)}
        core, observed = decode(signed_map(residual, perm))
        assert core == {abs(perm[x]) for x in active}
        assert observed == signed_map(expected, perm)
        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    rng = Random(27041)
    star = list(combinations(range(4), 2))
    assert star[:3] == [(0, 1), (0, 2), (0, 3)]
    opposite = [star[0], star[-1], *star[1:-1]]
    for name, edges, drop in [("adjacent", star, {0, 1, 2}),
                              ("opposite", opposite, {0, 1})]:
        n = 0
        for charges in ((1, 0, 0, 0), (0, 1, 1, 1)):
            oriented = [(u, v) if rng.getrandbits(1) else (v, u) for u, v in edges]
            n += test_cut(rng, oriented, charges, drop)
        print(name, "charged cores recovered", n)
