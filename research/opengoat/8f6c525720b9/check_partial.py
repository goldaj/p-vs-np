"""Recover partial selector words from signed residuals with shuffled names.

Adapted from the complete-word decoder in research/codex/709283727c45.
The decoder receives no construction labels, selector positions or values.
The tests also construct a tie order depending on earlier branch outcomes.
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


def restrict(clauses, word):
    n = len(word)
    true = {(23*n+i+1) * (2*b-1) for i, b in enumerate(word) if b is not None}
    false = {-x for x in true}
    left = {c - false for c in clauses if c.isdisjoint(true)}
    k = len(true)
    assert len(left) == 78*n + 2 - 8*k
    assert all(2 <= len(c) <= 3 and c.isdisjoint(opposite(c)) for c in left)
    paired = Counter()
    seen = Counter()
    graph = defaultdict(set)
    for c in left:
        seen.update(c)
        support = {abs(x) for x in c}
        for u in support:
            graph[u].update(support)
        if len(c) == 3:
            assert all(frozenset(p) not in left for p in combinations(c, 2))
            if min(c) > 0 and opposite(c) in left:
                paired.update(c)
    assert len(graph) == 24*n-k
    connected, todo = set(), {next(iter(graph))}
    while todo:
        vertex = todo.pop()
        connected.add(vertex)
        todo.update(graph[vertex] - connected)
    assert len(connected) == len(graph)
    for x in connected:
        assert seen[x] and seen[-x] and seen[x] >= seen[-x]
        if x > 23*n:
            assert paired[x] == 8
        else:
            assert 0 < paired[x] <= (4 if x <= 7*n else 5)
    return left


def scramble(clauses, rng):
    old = sorted({abs(x) for c in clauses for x in c})
    labels = [i*rng.choice((-1, 1)) for i in range(1, len(old)+1)]
    rng.shuffle(labels)
    switch = dict(zip(old, labels))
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
    third, tags, free = {}, set(), {}
    for c in f:
        if len(c) != 3 or opposite(c) not in f:
            continue
        r = c & positive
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
    return tuple(answer)


def adaptive(n):
    """Choose from opposite ends after a zero versus a one."""
    seen = set()

    def visit(word, reverse):
        assert word not in seen
        seen.add(word)
        available = [i for i, b in enumerate(word) if b is None]
        if not available:
            return
        i = available[-1 if reverse else 0]
        for b in (0, 1):
            visit(word[:i] + (b,) + word[i+1:], bool(b))

    visit((None,)*n, False)
    assert len(seen) == 2**(n+1)-1
    return seen


def check(n, exhaustive):
    rng = Random(4581 + n)
    formula_n = formula(n)
    search = adaptive(n)
    if exhaustive:
        words = product((None, 0, 1), repeat=n)
    else:
        # Keep all words in the adaptive trace, with a reproducible order.
        words = sorted(search, key=lambda a: tuple(-1 if b is None else b for b in a))
    recovered = set()
    for word in words:
        encoded = scramble(restrict(formula_n, word), rng)
        result = recover(encoded)
        assert word == result and result not in recovered
        recovered.add(result)
    assert search <= recovered
    if exhaustive:
        assert len(recovered) == 3**n
    print(f"n={n} decoded={len(recovered)} exhaustive={exhaustive} "
          f"search={len(search)} frontier={2**n}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    for size in (5, 7, 9):
        check(size, size < 9)
