"""Build the formulas and decode selector words after signed relabeling.

Run with ordinary Python 3 and assertions enabled. Index 0 on the ring is
a mathematical index. Literals in the implementation use signed integers
starting at 1, so that both signs are always representable.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random


def opposite(clause):
    return frozenset(-x for x in clause)


def formula(n):
    m = 16*n
    clauses = []

    def pair(*vertices):
        c = frozenset(vertices)
        clauses.extend((c, opposite(c)))

    def point(block, index):
        return 7*(block % n) + index

    def ring(j):
        return 7*n + 1 + j % m

    for i in range(n):
        for a, b, c in combinations(range(1, 8), 3):
            if a ^ b ^ c == 0 and (a, b, c) != (1, 2, 3):
                pair(point(i, a), point(i, b), point(i, c))
        pair(point(i, 1), point(i, 2), point(i+1, 1))
    for j in range(m):
        pair(ring(j), ring(j+2), ring(j+5))
        clauses.append(frozenset((ring(j), ring(j+3), ring(j+6))))
    pair(point(0, 4), ring(0), ring(3))
    for i in range(n):
        for t in range(0, 16, 2):
            pair(23*n + 1 + i, ring(16*i+t), ring(16*i+t+1))
    assert len(clauses) == len(set(clauses)) == 78*n + 2
    return clauses


def simplify(clauses, bits):
    n = len(bits)
    true = {(23*n + i + 1) * (1 if b else -1) for i, b in enumerate(bits)}
    false = {-x for x in true}
    left = [c - false for c in clauses if c.isdisjoint(true)]
    assert len(left) == len(set(left)) == 70*n + 2
    assert Counter(map(len, left)) == {2: 8*n, 3: 62*n + 2}
    assert all(c.isdisjoint(opposite(c)) for c in left)
    seen = set().union(*left)
    assert seen == {-x for x in seen} and len(seen) == 46*n
    # Only a binary clause could strictly subsume another clause here.
    binary = {c for c in left if len(c) == 2}
    for c in left:
        if len(c) == 3:
            assert all(frozenset(p) not in binary for p in combinations(c, 2))
    return left


def scramble(clauses, n, rng):
    labels = list(range(1, 23*n+1))
    rng.shuffle(labels)
    switch = [0] + [v*rng.choice((-1, 1)) for v in labels]
    return {frozenset(switch[abs(x)] * (1 if x > 0 else -1) for x in c)
            for c in clauses}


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
    third, tags = {}, set()
    for c in f:
        if len(c) != 3 or opposite(c) not in f:
            continue
        r = c & positive
        if len(r) == 2:
            tags.add(r)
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
    for i in range(0, m, 16):
        block = []
        for j in range(i, i+16, 2):
            pair = frozenset((y[j], y[j+1]))
            assert (pair in f) != (opposite(pair) in f)
            block.append(int(opposite(pair) in f))
        assert len(set(block)) == 1
        answer.append(block[0])
    return tuple(answer)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    rng = Random(20261216)
    for n in (5, 7, 9):
        base = formula(n)
        decoded = set()
        for word in product((0, 1), repeat=n):
            residual = simplify(base, word)
            result = recover(scramble(residual, n, rng))
            assert result == word
            decoded.add(result)
        assert len(decoded) == 2**n
        print(f"n={n} clauses={len(residual)} distinct decoded words={len(decoded)}")
