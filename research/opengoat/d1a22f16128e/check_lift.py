"""Decode arbitrary complementary ternary cores hidden by signed relabelling.

The solver sees the clause set only. The independently generated switch
is kept by the test harness to verify the exact positive literal order.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random


def opposite(clause):
    return frozenset(-x for x in clause)


def formula(n, core, tag):
    m = 16*n
    offset = max(abs(v) for row in core for v in row)
    assert 1 <= tag <= offset
    clauses = set()

    def pair(*vertices):
        assert len(set(map(abs, vertices))) == len(vertices) == 3
        c = frozenset(vertices)
        clauses.update((c, opposite(c)))

    def ring(j):
        return offset + 1 + j % m

    for row in core:
        pair(*row)
    for j in range(m):
        pair(ring(j), ring(j+2), ring(j+5))
        clauses.add(frozenset((ring(j), ring(j+3), ring(j+6))))
    pair(tag, ring(0), ring(3))
    for i in range(n):
        for t in range(0, 16, 2):
            pair(offset+m+1+i, ring(16*i+t), ring(16*i+t+1))
    return clauses, offset


def restrict(clauses, offset, word):
    n = len(word)
    true = {(offset+16*n+i+1) * (2*b-1) for i, b in enumerate(word) if b is not None}
    false = {-x for x in true}
    left = {c - false for c in clauses if c.isdisjoint(true)}
    assert len(left) == len(clauses) - 8*len(true)
    assert all(2 <= len(c) <= 3 and c.isdisjoint(opposite(c)) for c in left)
    seen = set().union(*left)
    assert opposite(seen) == seen
    for c in left:
        if len(c) == 3:
            assert all(frozenset(p) not in left for p in combinations(c, 2))
    return left


def scramble(clauses, rng):
    old = sorted({abs(x) for c in clauses for x in c})
    labels = [i*rng.choice((-1, 1)) for i in range(1, len(old)+1)]
    rng.shuffle(labels)
    switch = dict(zip(old, labels))
    return {frozenset(switch[abs(x)] * (1 if x > 0 else -1) for x in c)
            for c in clauses}, switch


def recover(f):
    unmatched = [c for c in f if len(c) == 3 and opposite(c) not in f]
    positive = set().union(*unmatched)
    assert positive.isdisjoint({-x for x in positive})
    m = len(positive)
    assert m == len(unmatched) and m % 16 == 0
    codeg = Counter(frozenset(e) for c in unmatched for e in combinations(c, 2))
    edges = {e for e, count in codeg.items() if count == 2}
    assert len(edges) == m
    adj = defaultdict(set)
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(adj[x]) == 2 for x in positive)
    signs = {abs(x): x for x in positive}
    third, tags, free = {}, set(), {}
    for c in f:
        if len(c) != 3 or opposite(c) not in f:
            continue
        support = {abs(x) for x in c}
        ring = {signs[x] for x in support if x in signs}
        assert len(ring) in (0, 2, 3)
        if not ring:
            continue
        assert ring <= c or opposite(ring) <= c
        if not ring <= c:
            continue
        r = frozenset(ring)
        if len(r) == 2:
            if r in edges:
                tags.add(r)
            else:
                selector, = c - r
                assert r not in free
                free[r] = selector
        elif len(r) == 3:
            hit = [frozenset(e) for e in combinations(r, 2) if frozenset(e) in edges]
            assert len(hit) == 1 and hit[0] not in third
            third[hit[0]], = r - hit[0]
    assert set(third) == edges and len(tags) == 1
    tag, = tags

    def attempt(a, b):
        # Starting from images of 0 and 3, propagate the directed edges
        # at offsets +3 and -2. Together these offsets reach every residue.
        queue = deque([(0, a, b)])
        mapping = {}
        while queue:
            i, u, v = queue.popleft()
            if i in mapping:
                if mapping[i] != (u, v):
                    return None
                continue
            if v not in adj[u]:
                return None
            mapping[i] = (u, v)
            w, = adj[v] - {u}
            queue.append(((i+3) % m, v, w))
            queue.append(((i-2) % m, third[frozenset((u, v))],
                          third[frozenset((v, w))]))
        assert len(mapping) == m
        order = [mapping[i][0] for i in range(m)]
        if len(set(order)) != m:
            return None
        return order

    a, b = tag
    options = [attempt(a, b), attempt(b, a)]
    assert options.count(None) == 1
    y = next(z for z in options if z is not None)
    answer = []
    used = set()
    for i in range(0, m, 16):
        block = []
        selectors = set()
        for j in range(i, i+16, 2):
            pair = frozenset((y[j], y[j+1]))
            cases = [pair in f, opposite(pair) in f, pair in free]
            assert sum(cases) == 1
            if pair in free:
                selectors.add(free[pair])
                block.append(None)
            else:
                block.append(int(opposite(pair) in f))
        assert len(set(block)) == 1
        if block[0] is None:
            v, = selectors
            assert abs(v) not in used
            used.add(abs(v))
        answer.append(block[0])
    assert len(free) == 8 * len(used)
    # Both directions, including that neither binary is present for an unset bit.
    observed = {(u, t) for c in f if len(c) == 2 for t in (0, 1)
                for u in (opposite(c) if t else c) if u in positive}
    assert observed == {(x, answer[j//16]) for j, x in enumerate(y)
                        if answer[j//16] is not None}
    return tuple(answer), y


def check(n, cases):
    rng = Random(n + 2113)
    # The complete complementary table on three variables and a disconnected
    # signed pair. The second family has high-degree vertices, repeated supports
    # with different phases, and repeated clauses before deduplication.
    dense = [row for row in combinations(range(1, 8), 3)]
    cores = [[(1, 2*a, 3*b) for a, b in product((-1, 1), repeat=2)] + [(4, -5, 6)],
             dense + [(1, -2, 3), (-1, 2, -3), (2, -5, -6)]]
    inputs = []
    for core in cores:
        for tag in sorted({abs(x) for row in core for x in row}):
            inputs.append(formula(n, core, tag))
    count = 0
    for word in cases:
        clauses, offset = inputs[count % len(inputs)]
        encoded, switch = scramble(restrict(clauses, offset, word), rng)
        output, order = recover(encoded)
        assert word == output
        assert order == [switch[offset+1+j] for j in range(16*n)]
        count += 1
    assert count >= len(inputs)
    print("selectors", n, "cases", count, "signed ring positions", 16*n*count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    for n in (5, 6):
        check(n, product((None, 0, 1), repeat=n))
    rng = Random(829)
    for n in (7, 9, 12, 16):
        sample = [tuple(rng.choice((0, 1, None)) for _ in range(n)) for _ in range(50)]
        check(n, sample)
