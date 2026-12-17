"""Trace writer and separate CNF checker for the decorated cubic parity graph.

No third-party packages. Vertex names are 0,...,n-1. The input JSON contains
order (a permutation), edges (ordered pairs) and ones (the odd charge set).
The checker sees only the input clauses and the proof, with identity sharing.
"""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path


LINES = ((1, 4, 5), (1, 6, 7), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 5, 6))


def bit(e, j):
    return 7*e + j


def block(e):
    clauses = {frozenset(bit(e, j) for j in (1, 2, 4))}
    for line in LINES:
        for sign in (-1, 1):
            clauses.add(frozenset(sign*bit(e, j) for j in line))
    return frozenset(clauses)


def xor_clauses(xs, charge):
    return frozenset(frozenset(-x if b else x for x, b in zip(xs, bits))
                     for bits in product(range(2), repeat=len(xs))
                     if sum(bits) % 2 != charge)


def pin(f, lit):
    return frozenset(c - {-lit} if -lit in c else c for c in f if lit not in c)


def literals(f):
    return set().union(*f)


def component(f, x):
    # Return exactly the connected clause component of the named bit.
    assert x > 0 and (x in literals(f) or -x in literals(f))
    seen = {x}
    old = -1
    while len(seen) != old:
        old = len(seen)
        for c in f:
            if any(abs(v) in seen for v in c):
                seen.update(map(abs, c))
    return frozenset(c for c in f if any(abs(v) in seen for v in c))


def verify(initial, nodes, root):
    """Check all reachable instructions, including the actual CNF on every hit.

    An instruction number may occur as a child repeatedly. A second visit must
    give exactly the same residual. Strictly earlier children forbid cycles.
    No graph metadata, parity steps or promises about private pins are used.
    """
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    assert type(root) is int and root == len(nodes)-1
    # Keep full residuals only for multiply referenced instructions.
    uses = Counter()
    for row in nodes:
        if row[0] == "branch":
            uses.update(row[-2:])
        elif row[0] != "empty":
            uses.update(row[-1:])
    todo, seen = [(root, initial)], {}
    hits = 0
    while todo:
        i, f = todo.pop()
        assert type(i) is int and 0 <= i < len(nodes)
        if i in seen:
            assert f == seen[i]
            hits += 1
            continue
        seen[i] = f if uses[i] > 1 else None

        def child(j, residual):
            assert type(j) is int and 0 <= j < i
            todo.append((j, residual))

        op, *args = nodes[i]
        if op == "empty":
            assert not args and frozenset() in f
        elif op == "branch":
            x, left, right = args
            assert type(x) is int and x > 0 and (x in literals(f) or -x in literals(f))
            child(left, pin(f, -x))
            child(right, pin(f, x))
        elif op in ("unit", "pure"):
            lit, j = args
            assert type(lit) is int and lit
            if op == "unit":
                assert frozenset({lit}) in f
            else:
                assert lit in literals(f) and -lit not in literals(f)
            child(j, pin(f, lit))
        elif op == "sub":
            small, large, j = args
            assert all(type(v) is int and v for v in (*small, *large))
            a, b = frozenset(small), frozenset(large)
            assert a in f and b in f and a < b
            child(j, f - {b})
        elif op == "component":
            x, j = args
            assert type(x) is int
            part = component(f, x)
            assert part and part < f
            child(j, part)
        else:
            raise ValueError("Unsupported instruction")
    assert len(seen) == len(nodes)
    return hits


def clean(f):
    """Give single-step justifications even for the deterministic reductions."""
    steps = []
    while frozenset() not in f:
        units = [next(iter(c)) for c in f if len(c) == 1]
        if units:
            v = min(units)
            steps.append(("unit", v))
            f = pin(f, v)
            continue
        # The input has width at most three. There are no units here.
        subs = [(tuple(sorted(d)), tuple(sorted(c)))
                for c in f if len(c) == 3 for x in c
                if (d := c - {x}) in f]
        if subs:
            small, large = min(subs)
            steps.append(("sub", small, large))
            f = f - {frozenset(large)}
            continue
        lits = literals(f)
        pure = [x for x in lits if -x not in lits]
        if not pure:
            break
        v = min(pure)
        steps.append(("pure", v))
        f = pin(f, v)
    return f, steps


def parts(vs, es, edges):
    adj = {v: set() for v in vs}
    for e in es:
        u, v = edges[e]
        adj[u].add(v)
        adj[v].add(u)
    while adj:
        todo, group = {min(adj)}, set()
        while todo:
            u = todo.pop()
            if u not in group:
                group.add(u)
                todo.update(adj.pop(u))
        yield frozenset(group)


class Instance:
    def __init__(self, data):
        order = self.order = tuple(data["order"])
        edges = self.edges = [tuple(e) for e in data["edges"]]
        ones = data["ones"]
        assert all(type(v) is int for v in (*order, *ones))
        assert all(len(e) == 2 and all(type(v) is int for v in e) for e in edges)
        assert sorted(order) == list(range(len(order)))
        assert len(set(ones)) == len(ones) and set(ones) <= set(order) and len(ones) % 2
        assert all(u != v for u, v in edges)
        assert len({frozenset(e) for e in edges}) == len(edges)
        assert Counter(v for e in edges for v in e) == Counter({v: 3 for v in order})
        self.vs = frozenset(order)
        self.es = frozenset(range(len(edges)))
        assert len(list(parts(self.vs, self.es, edges))) == 1
        self.rank = {v: i for i, v in enumerate(order)}
        self.charge = {v: int(v in ones) for v in order}
        self.inc = {v: {} for v in order}
        for e, (a, b) in enumerate(edges):
            self.inc[a][e] = bit(e, 1)
            self.inc[b][e] = bit(e, 2)
        self.initial = self.formula(self.vs, self.es, self.charge)

    def formula(self, vs, es, charge):
        clauses = set()
        for e in es:
            clauses.update(block(e))
        for v in vs:
            ports = [x for e, x in self.inc[v].items() if e in es]
            clauses.update(xor_clauses(ports, charge[v]))
        return frozenset(clauses)

    def widths(self):
        edges, vertices = 0, 0
        for i in range(len(self.order)):
            far = [v for a, b in self.edges for u, v in ((a, b), (b, a))
                   if self.rank[u] < i <= self.rank[v]]
            edges = max(edges, len(far))
            vertices = max(vertices, len(set(far)))
        return edges, vertices


class Writer:
    def __init__(self, instance):
        self.g = instance
        self.nodes = []
        self.table = {}
        self.max_at_rank = Counter()

    def emit(self, *record):
        self.nodes.append(record)
        return len(self.nodes)-1

    def before(self, steps, result):
        for step in reversed(steps):
            result = self.emit(*step, result)
        return result

    def private(self, f):
        f, steps = clean(f)
        if frozenset() in f:
            return self.before(steps, self.emit("empty"))
        bits = sorted(set(map(abs, literals(f))))
        assert 1 <= len(bits) <= 5
        x = bits[0]
        left, right = (self.private(pin(f, lit)) for lit in (-x, x))
        return self.before(steps, self.emit("branch", x, left, right))

    @staticmethod
    def select(f, x, steps):
        c = component(f, x)
        if c != f:
            steps.append(("component", x))
        return c

    def boundary(self, f, vs, es, charge, active=None):
        """Keep exactly one odd component. Only begin a cache entry at
        the least remaining vertex. A deletion may split off that vertex.
        """
        f, steps = clean(f)
        if frozenset() in f:
            return self.before(steps, self.emit("empty"))
        g = self.g
        assert sum(charge[v] for v in vs) % 2 == 1
        odd = next(c for c in parts(vs, es, g.edges) if sum(charge[v] for v in c) % 2)
        edges = frozenset(e for e in es if g.edges[e][0] in odd)
        # An odd isolated vertex would already have produced an empty clause.
        assert edges
        f = self.select(f, bit(min(edges), 3), steps)
        # Invariant check only. No replacement is made in the proof.
        assert f == clean(g.formula(odd, edges, charge))[0]
        v = min(odd, key=g.rank.get)
        if v == active:
            return self.before(steps, (yield self.process(f, odd, edges, charge, v)))

        # Verify that this is precisely the component at the indicated cut.
        tail = frozenset(g.order[g.rank[v]:])
        tail_edges = frozenset(e for e, (a, b) in enumerate(g.edges) if a in tail and b in tail)
        assert odd in parts(tail, tail_edges, g.edges)
        assert edges == frozenset(e for e in tail_edges if g.edges[e][0] in odd)
        frontier = sorted(u for u in odd if any(e not in edges for e in g.inc[u]))
        assert all(charge[u] == g.charge[u] for u in odd if u not in frontier)
        key = (v, tuple(charge[u] for u in frontier))
        if key in self.table:
            prior, proof = self.table[key]
            assert prior == f
            return self.before(steps, proof)
        self.max_at_rank[v] += 1
        assert self.max_at_rank[v] <= 2**max(0, len(frontier)-1)
        proof = yield self.process(f, odd, edges, charge, v)
        self.table[key] = (f, proof)
        return self.before(steps, proof)

    def process(self, f, vs, es, charge, v):
        if len(vs) == 2:
            # The two leaf units forced opposite pins in this last block.
            return self.private(f)
        g = self.g
        e = min(es & g.inc[v].keys())
        ends = g.edges[e]
        ports = tuple(g.inc[u][e] for u in ends)
        values = {x: charge[u] for u, x in zip(ends, ports) if len(es & g.inc[u].keys()) == 1}
        assert len(values) <= 1

        def visit(state, pins):
            state, steps = clean(state)
            if frozenset() in state:
                return self.before(steps, self.emit("empty"))
            if len(pins) < 2:
                x = next(x for x in ports if x not in pins)
                assert {x, -x} <= literals(state)
                left = yield visit(pin(state, -x), {**pins, x: 0})
                right = yield visit(pin(state, x), {**pins, x: 1})
                return self.before(steps, self.emit("branch", x, left, right))
            a, b = map(pins.get, ports)
            if a != b:
                sub = self.select(state, bit(e, 3), steps)
                assert all(7*e+3 <= abs(lit) <= 7*e+7 for lit in literals(sub))
                return self.before(steps, self.private(sub))
            changed = charge.copy()
            for u in ends:
                changed[u] ^= a
            proof = yield self.boundary(state, vs, es - {e}, changed, v)
            return self.before(steps, proof)

        return (yield visit(f, values))

    def run(self):
        g = self.g
        # Explicit DFS stack. The private truth tree alone uses recursion,
        # with at most five branch levels.
        stack = [self.boundary(g.initial, g.vs, g.es, g.charge)]
        result = None
        while stack:
            try:
                stack.append(stack[-1].send(result))
                result = None
            except StopIteration as done:
                result = done.value
                stack.pop()
        root = result
        proof = {"nodes": self.nodes, "root": root}
        hits = verify(g.initial, **proof)
        k, s = g.widths()
        assert len(self.table) <= len(g.vs) * 2**max(0, s-1)
        return proof, (k, s, len(self.table), len(self.nodes), hits)


def ladder(m, paired=True):
    assert m >= 5
    order = [x for i in range(m) for x in (i, i+m)] if paired else list(range(2*m))
    return dict(order=order, ones=[0], edges=[(i, (i+1) % (2*m)) for i in range(2*m)]
                + [(i, i+m) for i in range(m)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--input", type=Path)
    source.add_argument("--ladder", type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path)
    mode.add_argument("--verify", type=Path)
    args = parser.parse_args()
    data = (json.loads(args.input.read_text(encoding="utf-8"))
            if args.input else ladder(args.ladder))
    inst = Instance(data)
    if args.verify:
        proof = json.loads(args.verify.read_text(encoding="utf-8"))
        hits = verify(inst.initial, **proof)
        print("verified", len(proof["nodes"]), "nodes and", hits, "shared references")
        return
    proof, counts = Writer(inst).run()
    if args.write:
        with args.write.open("x", encoding="utf-8", newline="\n") as out:
            json.dump(proof, out, separators=(",", ":"))
            out.write("\n")
    print("verified: edge width, vertex width, cached states, instructions, shared references")
    print(*counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    main()
