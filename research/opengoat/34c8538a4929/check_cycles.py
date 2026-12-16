"""Construct and independently replay legal CNF traces for seven-bit edge blocks.

The builder uses a supplied graph and port order to select queries. The verifier
uses the input clause set and trace alone. No edge is replaced by its projection.
Run with standard Python 3 and assertions enabled.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random


LINES = ((1, 4, 5), (1, 6, 7), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 5, 6))


def bit(e, i):
    return 7*e + i


def block(e):
    return {bit(e, i) for i in range(1, 8)}


def support(f):
    return {abs(lit) for c in f for lit in c}


def literal(v, value):
    return v if value else -v


def incidences(edges):
    out = defaultdict(list)
    for e, (u, v) in edges.items():
        out[u].append((e, bit(e, 1)))
        out[v].append((e, bit(e, 2)))
    return out


def encode(edges, charges):
    """Used to create the input and to check the builder invariant only."""
    clauses = []
    for e in edges:
        for line in LINES:
            for sign in (-1, 1):
                clauses.append(frozenset(sign*bit(e, j) for j in line))
    vertices = incidences(edges)
    assert vertices.keys() == charges.keys()
    for u, row in vertices.items():
        for word in product((0, 1), repeat=len(row)):
            if sum(word) % 2 != charges[u]:
                clauses.append(frozenset(literal(x, 1-t) for (_, x), t in zip(row, word)))
    assert len(clauses) == len(set(clauses))
    return frozenset(clauses)


def assign(f, lit):
    return frozenset(c - {-lit} for c in f if lit not in c)


def saturate(f):
    trail = []
    while frozenset() not in f:
        units = [next(iter(c)) for c in f if len(c) == 1]
        if not units:
            break
        t = min(units, key=lambda x: (abs(x), x))
        trail.append(t)
        f = assign(f, t)
    return f, tuple(trail)


def stable(f):
    assert f and all(2 <= len(c) <= 3 for c in f)
    literals = {t for c in f for t in c}
    assert all(-t in literals for t in literals)
    assert all(frozenset(p) not in f for c in f if len(c) == 3 for p in combinations(c, 2))


def component(f, pivot):
    graph = defaultdict(set)
    for c in f:
        vs = {abs(t) for t in c}
        for v in vs:
            graph[v].update(vs)
    assert pivot in graph
    todo, seen = {pivot}, set()
    while todo:
        u = todo.pop()
        seen.add(u)
        todo.update(graph[u] - seen)
    return frozenset(c for c in f if any(abs(t) in seen for t in c))


def complement(f, flipped):
    return frozenset(frozenset(-x if abs(x) in flipped else x for x in c) for c in f)


def choose_cycle(edges):
    """Return a nonbridge and a path joining its endpoints without it."""
    for e, (u, v) in edges.items():
        graph = defaultdict(list)
        for j, (a, b) in edges.items():
            if j != e:
                graph[a].append((b, j))
                graph[b].append((a, j))
        todo, pred = deque([u]), {u: None}
        while todo:
            x = todo.popleft()
            for y, j in graph[x]:
                if y not in pred:
                    pred[y] = (x, j)
                    todo.append(y)
        if v in pred:
            path = []
            while v != u:
                v, j = pred[v]
                path.append(j)
            return e, path
    raise AssertionError("A finite connected graph of minimum degree two has a cycle.")


class Builder:
    def __init__(self):
        self.trace = []

    def node(self, kind, *args):
        self.trace.append((kind, *args))
        return len(self.trace) - 1

    def unit_node(self, trail, child):
        return self.node("unit", trail, child) if trail else child

    def wrong(self, f, e):
        """Both ports assigned oppositely. Query bit 4 and use units only."""
        stable(f)
        assert support(f) == block(e) - {bit(e, 1), bit(e, 2)}
        d = bit(e, 4)
        children = []
        for lit in (-d, d):
            end, trail = saturate(assign(f, lit))
            assert frozenset() in end
            children.append(self.unit_node(trail, self.node("empty")))
        return self.node("branch", d, *children)

    def visit(self, f, edges, charges):
        # The proof already has f, obtained by literal restriction and split.
        # This equality tests the invariant. The verifier does not use it.
        assert sum(charges.values()) % 2 == 1
        assert saturate(encode(edges, charges))[0] == f
        stable(f)
        assert component(f, min(support(f))) == f
        if len(edges) == 1:
            return self.wrong(f, next(iter(edges)))

        adj = incidences(edges)
        leaf = next((v for v in adj if len(adj[v]) == 1), None)
        if leaf is None:
            e, path = choose_cycle(edges)
        else:
            e, path = adj[leaf][0][0], []
        u, v = edges[e]
        first, second = bit(e, 1), bit(e, 2)
        smaller = {j: p for j, p in edges.items() if j != e}
        target = None
        target_formula = None

        def pinned(raw, a, b):
            nonlocal target, target_formula
            current, trail = saturate(raw)
            stable(current)
            local = component(current, bit(e, 3))
            rest = current - local
            assert support(local) == block(e) - {first, second}
            assert rest and component(rest, min(support(rest))) == rest
            if a != b:
                # The local component suffices to refute this branch.
                child = self.node("component", bit(e, 3), (), self.wrong(local, e))
            else:
                model = tuple(literal(bit(e, i), a if i == 3 else 1-a)
                              for i in range(3, 8))
                updated = dict(charges)
                for x in (u, v):
                    updated[x] ^= a
                    if x == leaf:
                        assert updated.pop(x) == 0
                assert saturate(encode(smaller, updated))[0] == rest
                if leaf is None and a == 1:
                    # Only the surviving bits are listed on the reuse arc.
                    flips = support(rest) & set().union(*(block(j) for j in path))
                    assert complement(rest, flips) == target_formula
                    proof = self.node("reuse", tuple(sorted(flips)), target)
                else:
                    proof = self.visit(rest, smaller, updated)
                    if leaf is None:
                        target, target_formula = proof, rest
                child = self.node("component", min(support(rest)), model, proof)
            return self.unit_node(trail, child)

        if leaf is not None:
            mate = second if leaf == u else first
            children = []
            for t in (0, 1):
                a, b = (charges[leaf], t) if leaf == u else (t, charges[leaf])
                children.append(pinned(assign(f, literal(mate, t)), a, b))
            return self.node("branch", mate, *children)

        children = []
        for a in (0, 1):
            after, trail = saturate(assign(f, literal(first, a)))
            stable(after)
            assert second in support(after) and component(after, second) == after
            replies = [pinned(assign(after, literal(second, b)), a, b) for b in (0, 1)]
            children.append(self.unit_node(trail, self.node("branch", second, *replies)))
        return self.node("branch", first, *children)


def verify(formula, trace, root):
    """Check all proof arcs against clauses alone, without charges or a graph."""
    checked = {}

    def set_true(f, lit):
        return frozenset(frozenset(x for x in c if x != -lit) for c in f if lit not in c)

    def visit(i, f):
        assert 0 <= i < len(trace) and i not in checked
        original = f
        kind, *args = trace[i]

        def go(j, g):
            assert 0 <= j < i
            visit(j, g)

        if kind == "empty":
            assert not args and frozenset() in f
        elif kind == "unit":
            units, j = args
            assert units
            for lit in units:
                assert frozenset({lit}) in f
                f = set_true(f, lit)
            go(j, f)
        elif kind == "branch":
            pivot, low, high = args
            assert pivot > 0 and pivot in support(f)
            stable(f)
            go(low, set_true(f, -pivot))
            go(high, set_true(f, pivot))
        elif kind == "component":
            pivot, model, j = args
            assert pivot in support(f)
            vertices = {pivot}
            while True:
                more = vertices.copy()
                for c in f:
                    if any(abs(x) in vertices for x in c):
                        more.update(abs(x) for x in c)
                if vertices == more:
                    break
                vertices = more
            keep = frozenset(c for c in f if any(abs(x) in vertices for x in c))
            other = f - keep
            assert keep and other and support(keep).isdisjoint(support(other))
            if model:
                assert len(model) == len(support(other))
                assert {abs(x) for x in model} == support(other)
                assert all(any(x in c for x in model) for c in other)
            go(j, keep)
        elif kind == "reuse":
            flips, j = args
            assert 0 <= j < i and j in checked and set(flips) <= support(f)
            # The signed map is the identity on names, with these sign changes.
            expected = checked[j]
            image = frozenset(frozenset(x * (-1 if abs(x) in flips else 1)
                                        for x in c) for c in f)
            assert image == expected
        else:
            raise AssertionError("Unknown rule")
        checked[i] = original

    visit(root, formula)
    assert len(checked) == len(trace)


def examples():
    yield "K4", list(combinations(range(4), 2))
    yield "K3,3", list(product(range(3), range(3, 6)))

    def prism(k):
        return ([(j+i, j+(i+1) % k) for j in (0, k) for i in range(k)]
                + [(i, i+k) for i in range(k)])

    yield "prism", prism(3)
    yield "Petersen", ([(i, (i+1) % 5) for i in range(5)] +
                       [(i+5, 5+(i+2) % 5) for i in range(5)] +
                       [(i, i+5) for i in range(5)])

    def half(j):
        return [(j+a, j+b) for a, b in combinations(range(4), 2) if (a, b) != (0, 1)] + [
            (j, j+4), (j+1, j+4)]

    yield "bridge", half(0) + half(5) + [(4, 9)]
    yield "prism24", prism(12)


def check(name, pairs, trials, rng):
    n = len({v for edge in pairs for v in edge})
    assert len(set(map(frozenset, pairs))) == len(pairs)
    assert all(u != v for u, v in pairs)
    m = len(pairs)
    q = m - n + 1
    count, longest = 0, 0
    for charges in trials:
        assert sum(charges) % 2 == 1
        rng.shuffle(pairs)
        edges = {i: (u, v) if rng.getrandbits(1) else (v, u)
                 for i, (u, v) in enumerate(pairs)}
        assert all(len(s) == 3 for s in incidences(edges).values())
        debt = dict(enumerate(charges))
        f = encode(edges, debt)
        assert len(f) == 12*m + 4*n
        proof = Builder()
        root = proof.visit(f, edges, debt)
        verify(f, proof.trace, root)
        counts = Counter(step[0] for step in proof.trace)
        assert counts["branch"] == 5*q + 2*(n-2) + 1
        assert counts["reuse"] == q
        assert counts["empty"] == 4*q + 2*(n-2) + 2
        longest = max(longest, len(proof.trace))
        count += 1
    print(f"{name:9} V={n:2} E={m:2} trials={count:3} branches={counts['branch']:3} "
          f"reuse={q:2} empty={counts['empty']:3} max_records={longest}")


def charge_words(n, rng):
    if n <= 6:
        yield from (w for w in product((0, 1), repeat=n) if sum(w) % 2)
    else:
        for i in range(8 if n == 10 else 2):
            a = [rng.getrandbits(1) for _ in range(n-1)]
            yield a + [1 - sum(a) % 2]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    rng = Random(74929)
    for name, pairs in examples():
        n = len({v for p in pairs for v in p})
        check(name, pairs, charge_words(n, rng), rng)
