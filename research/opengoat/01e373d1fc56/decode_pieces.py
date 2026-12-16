"""Recover the charged pieces from the signed residual CNF alone. Python 3."""
from collections import defaultdict
from itertools import product
from random import Random


def support(clause):
    return frozenset(abs(x) for x in clause)


def families(lines):
    """Connected components of intersecting complementary ternary supports."""
    adj = defaultdict(set)
    for line in lines:
        for i in line:
            adj[i].update(line)
    while adj:
        block = set()
        todo = {min(adj)}
        while todo:
            v = todo.pop()
            block.add(v)
            todo.update(adj.pop(v) - block)
        yield frozenset(block)


def truth_masks(width):
    # Bit a represents one assignment to the entire local block.
    return [sum(1 << a for a in range(1 << width) if (a >> i) & 1)
            for i in range(width)]


BITS = {w: truth_masks(w) for w in (6, 7)}


def reference(block, clauses, ports):
    """Independent literal counting. No port order or pin position is supplied."""
    size = len(block)
    assert size in (6, 7)
    masks = dict(zip(sorted(block), BITS[size]))
    models = (1 << (1 << size)) - 1
    for clause in clauses:
        sat = 0
        for literal in clause:
            sat |= masks[literal] if literal > 0 else ~masks[-literal]
        models &= sat
    answer = {}
    for p in ports:
        one = (models & masks[p]).bit_count()
        zero = models.bit_count() - one
        assert one != zero
        answer[p] = int(one < zero if size == 7 else one > zero)
    return answer


def components(vertices, edges):
    adj = {v: set() for v in vertices}
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    left = set(vertices)
    while left:
        todo = {left.pop()}
        found = set(todo)
        while todo:
            v = todo.pop()
            add = adj[v] - found
            found.update(add)
            todo.update(add)
        left.difference_update(found)
        yield frozenset(found)


def decode(formula):
    """Input is a set of clauses, each a frozenset of nonzero signed integers."""
    by_support = defaultdict(set)
    for clause in formula:
        by_support[support(clause)].add(clause)
    lines = {support(c) for c in formula
             if len(c) == 3 and frozenset(-x for x in c) in formula}
    vertices = {v for v in by_support if len(by_support[v]) == 4}
    owner = {p: v for v in vertices for p in v}
    assert len(owner) == 3 * len(vertices)
    blocks = list(families(lines))
    inside = {x: j for j, block in enumerate(blocks) for x in block}
    assert set(inside) == set().union(*(support(c) for c in formula))
    local = [[] for _ in blocks]
    for v, clauses in by_support.items():
        if v not in vertices:
            ids = {inside[x] for x in v}
            assert len(ids) == 1
            local[ids.pop()].extend(clauses)
    values = {}
    edges = set()
    for block, clauses in zip(blocks, local):
        ports = block & owner.keys()
        assert len(ports) == 2
        values.update(reference(block, clauses, ports))
        if len(block) == 7:
            endpoints = frozenset(owner[p] for p in ports)
            assert len(endpoints) == 2
            edges.add(endpoints)
    # A vertex bit is one iff its reference tuple falsifies one of the four clauses.
    charge = {}
    for vertex in vertices:
        violated = sum(all(values[abs(x)] == int(x < 0) for x in clause)
                       for clause in by_support[vertex])
        assert violated in (0, 1)
        charge[vertex] = violated
    assert len(list(components(vertices, edges))) == 1
    bridges = {e for e in edges if len(list(components(vertices, edges - {e}))) > 1}
    pieces = list(components(vertices, edges - bridges))
    return charge, edges, bridges, {p: sum(charge[v] for v in p) % 2 for p in pieces}


def ring(first, n):
    return [(first+i, first+((i+1) % n)) for i in range(n)]


LINES = ("145", "167", "246", "257", "347", "356")
H = ring(0, 3) + ring(3, 5) + [(0, 3)]
Q = [(1, 4), (2, 6), (5, 7)]
PINS = list(product(range(3, 8), (0, 1)))


def trial(rng, pins, charges):
    """Build a cubic graph with a three-cycle, a five-cycle and a bridge."""
    assert sum(charges) % 2 == 1
    clauses = set()
    ports = defaultdict(list)
    fixed = []
    for edge_index, (u, v) in enumerate(H + Q):
        offset = 7 * edge_index
        p, q = (offset + 1, offset + 2)
        if rng.randrange(2):
            u, v = v, u
        ports[u].append(p)
        ports[v].append(q)
        for word in LINES:
            for sign in (-1, 1):
                clauses.add(frozenset(sign * (offset + int(i)) for i in word))
        clauses.add(frozenset(offset+i for i in (1, 2, 4)))
        if edge_index >= len(H):
            k, t = pins[edge_index-len(H)]
            bit = t if k == 3 else 1 - t
            fixed.append((offset + k) * (1 if bit else -1))
    for v, triple in ports.items():
        assert len(triple) == 3
        for word in product((0, 1), repeat=3):
            if sum(word) % 2 != charges[v]:
                clauses.add(frozenset(-x if b else x for x, b in zip(triple, word)))
    rng.shuffle(fixed)
    for unit in fixed:
        clauses = {c - {-unit} for c in clauses if unit not in c}

    signs = set().union(*clauses)
    assert signs == {-x for x in signs} and min(map(len, clauses)) == 2
    # Subsumption occurs only for binary clauses contained in one ternary.
    binary = {c for c in clauses if len(c) == 2}
    deletable = sorted((c for c in clauses if any(d < c for d in binary)), key=sorted)
    assert len(deletable) == sum(k in (5, 6) and t == 1 for k, t in pins)

    samples = 0
    for flags in product((False, True), repeat=len(deletable)):
        raw = clauses - {d for d, yes in zip(deletable, flags) if yes}
        old = sorted(x for x in signs if x > 0)
        new = list(range(1, len(old) + 1))
        rng.shuffle(new)
        image = {x: y * rng.choice((-1, 1)) for x, y in zip(old, new)}
        formula = {frozenset(image[l] if l > 0 else -image[-l] for l in c)
                   for c in raw}
        charge, edges, bridges, sums = decode(formula)
        # Only the test oracle below sees the permutation or the original data.
        label = {v: frozenset(abs(image[p]) for p in ports[v]) for v in ports}
        assert edges == {frozenset((label[u], label[v])) for u, v in H}
        assert bridges == {frozenset((label[0], label[3]))}
        for v in ports:
            expected = (charges[v] + sum(t for e, (_, t) in zip(Q, pins) if v in e)) % 2
            assert charge[label[v]] == expected
        for piece in (set(range(3)), set(range(3, 8))):
            across = sum(t for (u, v), (_, t) in zip(Q, pins) if (u in piece) != (v in piece))
            expected = (sum(charges[v] for v in piece) + across) % 2
            assert sums[frozenset(label[v] for v in piece)] == expected
        samples += 1
    return samples


if __name__ == "__main__":
    rng = Random(3801)
    odd = [c for c in product((0, 1), repeat=8) if sum(c) % 2]
    all_pins = sum(trial(rng, p, rng.choice(odd)) for p in product(PINS, repeat=len(Q)))
    all_charges = sum(trial(rng, ((3, 0), (5, 1), (7, 1)), q) for q in odd)
    print("All pin triples, signed snapshots:", all_pins)
    print("One pin triple, all odd charges, signed snapshots:", all_charges)
    print("Total:", all_pins + all_charges)
