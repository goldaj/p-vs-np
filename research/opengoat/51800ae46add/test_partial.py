"""Signed-clause decoding audit. Only the Python standard library is needed."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

LINES = ((1, 4, 5), (1, 6, 7), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 5, 6))
SWAP = (0, 2, 1, 3, 4, 6, 5, 7)


def var(e, j):
    return 7*e + j


def negative(c):
    return frozenset(-x for x in c)


def block(e):
    f = set()
    for line in LINES:
        c = frozenset(var(e, i) for i in line)
        f.update((c, negative(c)))
    f.add(frozenset(var(e, i) for i in (1, 2, 4)))
    return f


def parity(xs, demand):
    return {frozenset(-v if b else v for b, v in zip(bits, xs))
            for bits in product(range(2), repeat=len(xs)) if sum(bits) % 2 != demand}


def original(m):
    n = 2*m
    f = set().union(*(block(e) for e in range(3*m)))
    for i in range(n):
        ports = (var((i-1) % n, 2), var(i, 1), var(n+i % m, 1+i//m))
        f.update(parity(ports, int(i == 0)))
    return f


def substitute(f, assignment):
    good = {v if b else -v for v, b in assignment.items()}
    bad = negative(good)
    return {c - bad for c in f if not (c & good)}


def minimal(f):
    return {c for c in f
            if not any(frozenset(s) in f for k in range(len(c)) for s in combinations(c, k))}


def no_forced_step(f):
    literals = set().union(*f)
    assert literals == negative(literals) and min(map(len, f)) >= 2


def local_audit():
    f = block(0)
    assert {frozenset((1 if j > 0 else -1)*SWAP[abs(j)] for j in c)
            for c in f} == f
    for bit in (0, 1):
        first = minimal(substitute(f, {1: bit}))
        no_forced_step(first)
        for end in (bit, bit ^ 1):
            private = substitute(first, {2: end})
            assert not ({1, 2, -1, -2} & set().union(*private))
            solutions = [s for s in product((0, 1), repeat=5)
                         if not substitute(private, dict(zip(range(3, 8), s)))]
            assert len(solutions) == ((4+bit) if end == bit else 0)
            if end == bit:
                assert (bit,) + (1-bit,)*4 in solutions


def rename(f, morphism):
    return {frozenset((1 if v > 0 else -1)*morphism[abs(v)] for v in c)
            for c in f}


def canonical(bits):
    return min(tuple(bits[(a+s*i) % len(bits)] for i in range(len(bits)))
               for a in range(len(bits)) for s in (-1, 1))


def components(lines):
    graph = defaultdict(set)
    for l in lines:
        for x in l:
            graph[x].update(l)
    while graph:
        pending, part = {min(graph)}, set()
        while pending:
            x = pending.pop()
            if x not in part:
                part.add(x)
                pending.update(graph.pop(x))
        yield part


def forced_port(outside, port):
    # Satisfiable isolated components do not affect this one.
    parts = list(components([frozenset(map(abs, c)) for c in outside]))
    group, = (g for g in parts if port in g)
    assert len(group) == 6
    local = [c for c in outside if abs(next(iter(c))) in group]
    values = set()
    for b in product((0, 1), repeat=len(group)):
        assignment = dict(zip(group, b))
        if not substitute(local, assignment):
            values.add(assignment[port])
    bit, = values
    return bit


def decode(f):
    # Identify complete blocks and orient all their bits.
    pairs = {c for c in f if len(c) == 3 and negative(c) in f}
    lines = {frozenset(map(abs, c)) for c in pairs}
    blocks = [b for b in components(lines) if len(b) == 7]
    owner = {x: j for j, b in enumerate(blocks) for x in b}
    incidence = Counter(x for line in lines for x in line)
    polarity, ports = {}, set()
    crossing = defaultdict(set)
    outside = []
    for c in f:
        ids = frozenset(map(abs, c))
        inside = {owner[x] for x in ids if x in owner}
        if len(inside) >= 2:
            crossing[ids].add(c)
        elif not inside:
            outside.append(c)
        elif c not in pairs:
            assert len(ids) == 3 and ids <= owner.keys()
            for v in c:
                polarity[abs(v)] = 1 if v > 0 else -1
                if incidence[abs(v)] == 2:
                    ports.add(abs(v))
    assert len(ports) == 2*len(blocks)
    while len(polarity) < len(owner):
        before = len(polarity)
        for c in pairs:
            known = {polarity[abs(v)] * (1 if v > 0 else -1)
                     for v in c if abs(v) in polarity}
            if known:
                s, = known
                for v in c:
                    polarity[abs(v)] = s * (1 if v > 0 else -1)
        assert before < len(polarity)

    # Replace each crossing support by one vertex. Every intact
    # edge joins exactly two vertices. Correct the pending endpoint.
    ends = defaultdict(list)
    values, pending = {}, []
    for i, (ids, clauses) in enumerate(crossing.items()):
        attached = ids & owner.keys()
        assert attached <= ports and len(attached) in (2, 3)
        for x in attached:
            ends[owner[x]].append(i)
        ext = {}
        if ids - attached:
            p, = ids - attached
            pending.append(i)
            ext[p] = forced_port(outside, p)
        reduced = substitute(clauses, ext)
        assert len(reduced) == 2 ** (len(attached) - 1)
        bad, = {sum(v*polarity[abs(v)] < 0 for v in c) % 2 for c in reduced}
        values[i] = (2 if len(attached) == 3 else 0) + (1-bad)
    assert len(pending) <= 1
    adj = defaultdict(set)
    for u, v in ends.values():
        adj[u].add(v)
        adj[v].add(u)
    assert len(adj) == len(values)
    assert all(len(adj[x]) == 2 + (values[x] >> 1) for x in adj)

    # Trace the maximal paths between trivalent vertices. Record
    # both the next core vertex and the first step of the path.
    high = {i for i in adj if len(adj[i]) == 3}
    assert len(high) >= 8
    core = defaultdict(dict)
    for i in high:
        for j in adj[i]:
            a, b = i, j
            while b not in high:
                t, = adj[b] - {a}
                a, b = b, t
            assert b not in core[i]
            core[i][b] = j
    rim = {i: set(a) for i, a in adj.items()}
    for i in high:
        c, = (x for x in core[i] if all(
            (core[x].keys() & core[y].keys()) - {i}
            for y in core[i] if y != x))
        assert core[i][c] == c
        rim[i].remove(c)
    order = [0]
    prev, cur = 0, min(rim[0])
    while cur != 0:
        assert cur not in order and len(rim[cur]) == 2
        order.append(cur)
        nxt, = rim[cur] - {prev}
        prev, cur = cur, nxt
    assert len(order) == len(values) and len(order) % 2 == 0
    m = len(order)//2
    for i, v in enumerate(order):
        if v in high:
            assert adj[v] - rim[v] == {order[(i+m) % (2*m)]}
    return canonical(tuple(values[v] for v in order)), len(pending), len(high)//2


def check(m, rng):
    n = 2*m
    f = original(m)
    cases = [0, 0]
    for k in range(m-3):
        for chosen in combinations(range(m), k):
            for word in product((0, 1), repeat=k):
                fixed = dict(zip(chosen, word))
                expected = canonical(tuple(
                    (2 if i % m not in fixed else fixed[i % m]) ^ int(i == 0)
                    for i in range(n)))
                # None is the between-chords phase. Otherwise leave one
                # of the two ports unset on one of the chosen chords.
                for missing in [None, *product(chosen, (1, 2))]:
                    pins = {var(n+i, j): b for i, b in fixed.items()
                            for j in (1, 2) if (i, j) != missing}
                    state = substitute(f, pins)
                    serial = sum(cases)
                    if serial % 2:
                        state = minimal(state)
                    if serial % 3:
                        done = set(chosen)
                        if missing is not None:
                            done.remove(missing[0])
                        private = {var(n+i, j) for i in done for j in range(3, 8)}
                        state = {c for c in state if not set(map(abs, c)) <= private}
                    order = list(range(1, 21*m+1))
                    perm = order.copy()
                    rng.shuffle(perm)
                    morph = {i: x*rng.choice((-1, 1)) for i, x in zip(order, perm)}
                    got = decode(rename(state, morph))
                    half = int(missing is not None)
                    assert got == (expected, half, m-k), (m, fixed, missing, got, expected)
                    cases[half] += 1
    print("m", m, "complete", cases[0], "between pins", cases[1])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    local_audit()
    for b in (0, 1):
        for j in (1, 2):
            s = minimal(substitute(block(0), {j: b}))
            no_forced_step(s)
            assert forced_port(s, 3-j) == b
    rng = Random(51800)
    for m in range(5, 8):
        check(m, rng)
