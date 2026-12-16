"""Recover a signed instance, build a literal-query tree and replay its leaves.

Use Python 3.10+ without -O. The recognizer does not use a witness from the
generator. Every returned name is an oriented literal from the input.
"""
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from itertools import combinations, permutations
from random import Random


def opposite(c):
    return frozenset(-x for x in c)


def canonical(n):
    """Use nonzero vectors 1,...,7 on each punctured Fano plane."""
    clauses = []

    def add(*triple):
        clauses.extend((triple, tuple(-x for x in triple)))

    def point(i, j):
        return 7 * (i % n) + j

    def ring(j):
        return 7 * n + 1 + j % (16 * n)

    for i in range(n):
        for a, b, c in combinations(range(1, 8), 3):
            if a ^ b ^ c == 0 and c != 3:
                add(point(i, a), point(i, b), point(i, c))
        add(point(i, 1), point(i, 2), point(i + 1, 1))
    for j in range(16 * n):
        add(ring(j), ring(j + 2), ring(j + 5))
        clauses.append((ring(j), ring(j + 3), ring(j + 6)))
    add(point(0, 4), ring(0), ring(3))
    for i in range(n):
        for j in range(16 * i, 16 * (i + 1), 2):
            add(23 * n + 1 + i, ring(j), ring(j + 1))
    return list(map(frozenset, clauses))


def rename(clauses, image):
    return [frozenset(image[abs(x)] * (1 if x > 0 else -1) for x in c)
            for c in clauses]


class Invalid(ValueError):
    pass


def require(condition):
    if not condition:
        raise Invalid("not a signed instance")


def single(values):
    values = set(values)
    require(len(values) == 1)
    return next(iter(values))


def directions(ring, adjacency, third, tag):
    """Extend each order of the tag via the steps +3 and -2."""
    m = len(ring)
    for a, b in permutations(tag):
        queue = deque([(0, a, b)])
        edges = {}
        while queue:
            i, u, v = queue.popleft()
            if i in edges:
                if edges[i] != (u, v):
                    break
                continue
            if v not in adjacency[u]:
                break
            edges[i] = u, v
            w = single(adjacency[v] - {u})
            queue.append(((i + 3) % m, v, w))
            queue.append(((i - 2) % m, third[frozenset((u, v))],
                          third[frozenset((v, w))]))
        else:
            if len(edges) == m and {u for u, _ in edges.values()} == ring:
                yield [edges[j][0] for j in range(m)]


def blocks_from(core, tagpoint, n):
    """The tag selects point 4 in block zero. Other blocks are independent."""
    counts = Counter(v for c in core for v in c)
    adj = defaultdict(set)
    for line in core:
        for v in line:
            adj[v].update(line - {v})
    blocks = {}
    for c, degree in counts.items():
        if degree != 2:
            continue
        four = adj[c]
        require(len(four) == 4)
        common = set.intersection(*(adj[v] for v in four)) - {c}
        require(len(common) == 2)
        a = single(v for v in common if counts[v] == 4)
        b = single(common - {a})
        require(a not in blocks)
        for d, e, f, g in permutations(four):
            if tagpoint in four and tagpoint != d:
                continue
            lines = ((a, d, e), (a, f, g), (b, d, f),
                     (b, e, g), (c, d, g), (c, e, f))
            if all(frozenset(t) in core for t in lines):
                blocks[a] = (a, b, c, d, e, f, g)
                break
        require(a in blocks)
    require(len(blocks) == n)
    require(len(set().union(*map(set, blocks.values()))) == 7 * n)
    first = single(a for a, block in blocks.items() if block[3] == tagpoint)
    order = []
    a = first
    for _ in range(n):
        require(a in blocks)
        order.append(blocks[a])
        a = single((adj[a] & adj[blocks[a][1]]) - set(blocks[a]))
    require(a == first and len(set(order)) == n)
    return order


def recognize(clauses):
    """Return all seven-point blocks or reject, including on malformed inputs."""
    require(all(len(c) == len(set(map(abs, c))) == 3 and 0 not in c for c in clauses))
    formula = set(map(frozenset, clauses))
    require(len(formula) == len(clauses))
    unpaired = {c for c in formula if opposite(c) not in formula}
    ring = set().union(*unpaired)
    n, rem = divmod(len(ring), 16)
    require(n >= 5 and n % 2 == 1 and not rem)
    require(len(formula) == 78 * n + 2 and len(unpaired) == len(ring))
    require(len({abs(v) for v in ring}) == len(ring))

    # A known oriented literal selects exactly one of two opposite clauses.
    incident = defaultdict(list)
    for c in formula - unpaired:
        for v in c:
            incident[v].append(c)
    positive = set(ring)
    queue = deque(positive)
    while queue:
        for c in incident[queue.popleft()]:
            for v in c:
                require(-v not in positive)
                if v not in positive:
                    positive.add(v)
                    queue.append(v)
    require(len(positive) == 24 * n)
    paired = {c for c in formula - unpaired if c <= positive}
    require(2 * len(paired) + len(unpaired) == len(formula))

    codeg = Counter(frozenset(e) for c in unpaired for e in combinations(c, 2))
    step3 = {e for e, count in codeg.items() if count == 2}
    adj = defaultdict(set)
    for x, y in step3:
        adj[x].add(y)
        adj[y].add(x)
    require(all(len(adj[x]) == 2 for x in ring))
    third, mixed, core = {}, {}, set()
    for c in paired:
        part = c & ring
        if not part:
            core.add(c)
        elif len(part) == 2:
            require(part not in mixed)
            mixed[part] = single(c - part)
        elif len(part) == 3:
            chosen = single(frozenset(e) for e in combinations(c, 2)
                            if frozenset(e) in step3)
            require(chosen not in third)
            third[chosen] = single(c - chosen)
        else:
            raise Invalid("one ring point in a paired support")
    require(set(third) == step3)
    tag = single(step3 & set(mixed))
    blocks = blocks_from(core, mixed[tag], n)
    for order in directions(ring, adj, third, tag):
        pairs = [frozenset(order[j:j + 2]) for j in range(0, len(order), 2)]
        if not all(p in mixed for p in pairs):
            continue
        selectors = [mixed[pairs[8 * i]] for i in range(n)]
        all_points = [v for block in blocks for v in block] + order + selectors
        if set(all_points) != positive or len(all_points) != len(positive):
            continue
        image = dict(enumerate(all_points, start=1))
        if set(rename(canonical(n), image)) == formula:
            return blocks
    raise Invalid("no full reconstruction")


@dataclass(frozen=True)
class Query:
    var: int
    left: object
    right: object


def query(lit, continuation):
    """The stored query always uses the original positive variable name."""
    return Query(abs(lit), continuation(lit < 0), continuation(lit > 0))


def terminal(block, z, value):
    """Both anchors have value t. Wrong answers close on original clauses."""
    a, b, c, d, e, f, g = block
    t = value

    def close(bit, *line):
        clause = frozenset(line)
        return opposite(clause) if bit else clause

    def split_d(bit):
        # For d=t force e, g, f in order. For d!=t force f, g, e.
        if bit == t:
            steps = [(e, t, (a, d, e)), (g, not t, (b, e, g)), (f, t, (a, f, g))]
        else:
            steps = [(f, not t, (b, d, f)), (g, t, (a, f, g)), (e, not t, (b, e, g))]

        def force(i):
            if i == len(steps):
                return query(c, lambda w: close(w, c, d, g) if w == bit else close(w, c, e, f))
            v, bad, line = steps[i]
            return query(v, lambda w: close(w, *line) if w == bad else force(i + 1))

        return force(0)

    return query(b, lambda w: close(t, a, b, z) if w == t else query(d, split_d))


def build(blocks):
    n = len(blocks)

    def visit(i, j, left, right):
        assert (left ^ right) != bool((j - i) % 2)
        if j - i == 1:
            return terminal(blocks[i], blocks[j % n][0], left)
        mid = (i + j) // 2

        def half(bit):
            if (left ^ bit) != bool((mid - i) % 2):
                return visit(i, mid, left, bit)
            return visit(mid, j, bit, right)

        return query(blocks[mid][0], half)

    return query(blocks[0][0], lambda t: visit(0, n, t, t))


def replay(clauses, tree):
    """A read-only check on the scrambled input. No recognized labels required."""
    original = set(map(frozenset, clauses))
    fixed = set()

    def walk(node):
        if not isinstance(node, Query):
            assert node in original and opposite(node) <= fixed
            return 1, 0
        v = node.var
        assert v > 0 and v not in fixed and -v not in fixed
        fixed.add(-v)
        a, ha = walk(node.left)
        fixed.remove(-v)
        fixed.add(v)
        b, hb = walk(node.right)
        fixed.remove(v)
        return a + b, 1 + max(ha, hb)

    return walk(tree)


def assign(formula, lit):
    return {c - {-lit} if -lit in c else c for c in formula if lit not in c}


def simplify(formula, stats):
    """Eager units and pure literals, with strict subsumption between rounds."""
    fixed = set()
    while frozenset() not in formula:
        formula = {c for c in formula
                   if not any(frozenset(part) in formula for k in range(1, len(c))
                              for part in combinations(c, k))}
        units = {next(iter(c)) for c in formula if len(c) == 1}
        if units:
            v = min(units)
            stats["units"] += 1
        else:
            literals = set().union(*formula)
            pure = {x for x in literals if -x not in literals}
            if not pure:
                break
            v = min(pure)
            stats["pure"] += 1
        fixed.add(v)
        formula = assign(formula, v)
    return formula, fixed


def components(formula):
    """Return labels on variables and the corresponding subformulas."""
    occurrences = defaultdict(set)
    for c in formula:
        for x in c:
            occurrences[abs(x)].add(c)
    labels = {}
    groups = []
    for seed in occurrences:
        if seed in labels:
            continue
        queue = deque([seed])
        part = set()
        while queue:
            v = queue.popleft()
            if v in labels:
                continue
            labels[v] = len(groups)
            for c in occurrences[v] - part:
                part.add(c)
                queue.extend(map(abs, c))
        groups.append(part)
    return labels, groups


def project(tree, formula, fixed, labels):
    """Restrict the proof and extract a refutation of one connected component."""
    if not isinstance(tree, Query):
        assert tree.isdisjoint(fixed)
        # Any deleted subsumed leaf has a surviving subset after restriction.
        for k in range(1, len(tree) + 1):
            for sub in combinations(tree, k):
                c = frozenset(sub)
                if c in formula:
                    return labels[abs(sub[0])], c
        raise AssertionError("lost a leaf")
    v = tree.var
    if v in fixed or -v in fixed:
        return project(tree.right if v in fixed else tree.left, formula, fixed, labels)
    i, a = project(tree.left, formula, fixed, labels)
    if i != labels.get(v):
        return i, a
    j, b = project(tree.right, formula, fixed, labels)
    if j != labels.get(v):
        return j, b
    return i, Query(v, a, b)


def replay_eager(clauses, tree):
    """Replay the policy with simplification and component selection at each node."""
    stats = Counter()

    def visit(formula, node, initial):
        reduced, forced = simplify(formula, stats)
        if frozenset() in reduced:
            stats["leaves"] += 1
            return
        assert reduced
        labels, groups = components(reduced)
        index, new = project(node, reduced, initial | forced, labels)
        stats["splits"] += int(len(groups) > 1)
        chosen = groups[index]
        assert isinstance(new, Query) and labels[new.var] == index
        visit(assign(chosen, -new.var), new.left, {-new.var})
        visit(assign(chosen, new.var), new.right, {new.var})

    visit(set(map(frozenset, clauses)), tree, set())
    return stats


def projected_example():
    """Two disconnected unsatisfiable components, plus a redundant pivot."""
    def square(i):
        return [frozenset((s * i, t * (i + 1))) for s in (-1, 1) for t in (-1, 1)]

    def proof(i):
        a, b, c, d = square(i)
        return Query(i, Query(i + 1, d, c), Query(i + 1, b, a))

    left, right = proof(1), proof(3)
    # Pivot 5 lies in an independent satisfiable component.
    formula = square(1) + square(3) + [frozenset((5, 6)), frozenset((-5, -6))]
    tree = Query(5, left, right)
    assert replay(formula, tree) == (8, 3)
    stats = replay_eager(formula, tree)
    assert stats["splits"] and stats["leaves"] == 2


def scramble(clauses, n, rng):
    # Sparse names test that the decoder does not index up to the largest ID.
    names = [(1 << 83) + 313 * i + 17 for i in range(24 * n)]
    rng.shuffle(names)
    image = {i: x * rng.choice((-1, 1)) for i, x in enumerate(names, 1)}
    out = [list(c) for c in rename(clauses, image)]
    for c in out:
        rng.shuffle(c)
    rng.shuffle(out)
    return out


def test(n, rng):
    source = canonical(n)
    count = 0
    for _ in range(16):
        formula = scramble(source, n, rng)
        blocks = recognize(formula)
        tree = build(blocks)
        leaves, height = replay(formula, tree)
        assert leaves == 22 * n and height == 7 + (n - 1).bit_length()
        if not count:
            stats = replay_eager(formula, tree)
            assert stats["leaves"] <= leaves
        count += 1
    print(f"n={n} trials={count} leaves={leaves} height={height} "
          f"eager_leaves={stats['leaves']} component_splits={stats['splits']}")


def negative_tests():
    base = canonical(5)
    assert len(base) == 392
    rejected = 0
    bad = [canonical(4), canonical(6), base[:-1], base + base[:1]]
    for i, c in enumerate(base):
        v = min(c, key=abs)
        bad.append(base[:i] + [(c - {v}) | {-v}] + base[i + 1:])
    for altered in bad:
        try:
            recognize(altered)
        except Invalid:
            rejected += 1
        else:
            raise AssertionError("unexpected reconstructed formula")
    print("malformed or out-of-family inputs rejected:", rejected)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all replay checks execute.")
    projected_example()
    negative_tests()
    generator = Random(20261216)
    for size in (5, 7, 9, 15, 31):
        test(size, generator)
