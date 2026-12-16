"""Check both first-merger constructions without a SAT solver or graph library."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, factorial


def support(clause):
    return frozenset(map(abs, clause))


def path(h, v):
    rows = [(-h if i == 0 else h, x, -y) for i, (x, y) in enumerate(zip(v, v[1:]))]
    return [*rows, (-v[0], v[2], v[-1])]


def core(h, v, fill_count):
    groups = [v[i:i + 3] for i in (4, 7, 10)]
    assert comb(len(v[4:-1]), 3) >= fill_count >= 30
    forced = [tuple(-a for a in g) for g in groups]
    forced += list(product(*groups))
    seen = {support(c) for c in forced}
    assert len(seen) == 30
    fill = forced.copy()
    for c in combinations(v[4:-1], 3):
        if len(fill) == fill_count:
            break
        if support(c) not in seen:
            fill.append(c)
    assert len(fill) == fill_count
    # In any assignment satisfying the three negative clauses, choose one
    # zero per group. The resulting positive transversal is in the formula.
    assert all(c in fill for c in product(*groups))
    return frozenset(map(frozenset, path(h, v) + fill))


def instance(t, mode):
    assert t >= 3 and mode in ("pure", "component")
    k, m, r = t*t, 2*t*t + 4, 2*t + 4
    h, w, auxiliary = 1, 2, 3
    x = list(range(4, 4 + k))
    v = list(range(4 + k, 4 + k + m))
    removed = {auxiliary}
    if mode == "pure":
        z = auxiliary
        extra = [(z, v[0], v[1]), (w, -z, v[3]), (-w, z, v[2])]
        A = [(z, a) for a in v[4:]]
    else:
        b = list(range(v[-1] + 1, v[-1] + r + 1))
        removed.update(b)
        extra = path(auxiliary, b) + [(w, v[0], b[0]), (-w, b[0], b[3])]
        used = {support(p) for c in extra for p in combinations(c, 2)}
        available = [p for p in combinations(b, 2) if support(p) not in used]
        assert len(available) == 2*k + 5*t - 1
        A = available[:2*k]
    assert len(A) == 2*k
    for i, a in enumerate(x):
        extra.extend([(a, *A[2*i]), (-a, *A[2*i+1])])
    variables = {h, w, *x, *v, *removed}
    fill_count = 5 * len(variables) - len(extra) - m
    assert fill_count == (11*k + 28 if mode == "pure" else 11*k + 8*t + 45)
    H = core(h, v, fill_count)
    F = H | frozenset(map(frozenset, extra))
    assert len(F) == len({support(c) for c in F}) == 5 * len(variables)
    assert all(len(support(c)) == 3 for c in F)
    assert {a for c in F for a in c} == variables | {-i for i in variables}
    pairs = Counter(support(p) for c in F for p in combinations(c, 2))
    assigned = {w, *x}
    crossing = [support(c) - assigned for c in F if support(c) & assigned]
    assert len(crossing) == 2*k + 2
    assert all(len(p) == 2 and pairs[p] == 1 for p in crossing)
    assert len(components(F)) == 1
    T = frozenset(c for c in F if not support(c) & assigned)
    return F, T, H, x, w, A, removed


def components(formula):
    graph = defaultdict(set)
    for c in formula:
        for i in support(c):
            graph[i].update(support(c))
    out = []
    left = set(graph)
    while left:
        todo, block = {min(left)}, set()
        while todo:
            u = todo.pop()
            block.add(u)
            todo.update(graph[u] - block)
        left.difference_update(block)
        out.append(frozenset(block))
    return set(out)


# The hub-link enumeration used in the unit-propagation example applies
# independently in each connected ternary component of this construction.
def automorphism_count(ternaries):
    """Enumerate support maps along the hub link, then determine all signs."""
    adjacency = defaultdict(set)
    supports = {}
    for c in ternaries:
        support = frozenset(map(abs, c))
        assert support not in supports
        supports[support] = c
        for x in support:
            adjacency[x].update(support - {x})
    degree = {u: len(row) for u, row in adjacency.items()}
    hub, = [u for u in degree if degree[u] == max(degree.values())]
    link = {v: set() for v in degree if v != hub}
    for c in supports:
        if hub in c:
            x, y = c - {hub}
            link[x].add(y)
            link[y].add(x)
    endpoints = [u for u in link if len(link[u]) == 1]
    isolated = [u for u in link if not link[u]]
    assert len(endpoints) == 2 and len(isolated) <= 1
    path = [endpoints[0]]
    while path[-1] != endpoints[1]:
        nxt, = link[path[-1]] - set(path)
        path.append(nxt)
    assert len(path) + len(isolated) == len(link)
    assert all(len(link[i]) == 2 for i in path[1:-1])

    count = 0
    for order in (path, list(reversed(path))):
        mapping = {hub: hub, **dict(zip(path, order))}
        if isolated:
            mapping[isolated[0]] = isolated[0]
        flips = {}
        for support, c in supports.items():
            dest = frozenset(mapping[x] for x in support)
            if dest not in supports:
                break
            for lit in c:
                image = mapping[abs(lit)] * (1 if lit > 0 else -1)
                flip = image not in supports[dest]
                if flips.setdefault(abs(lit), flip) != flip:
                    break
            else:
                continue
            break
        else:
            assert len(flips) == len(mapping)
            count += 1
    return count


def restrict(formula, values):
    true = {v if bit else -v for v, bit in values.items()}
    false = {-v for v in true}
    return frozenset(c - false for c in formula if c.isdisjoint(true))


def pure_literals(formula):
    lits = {a for c in formula for a in c}
    return {a for a in lits if -a not in lits}


def check(t, mode):
    F, T, H, x, w, A, removed = instance(t, mode)
    k = len(x)
    fixed = set().union(*(support(c) for c in H))
    blocks = components(T)
    assert set().union(*blocks) == fixed | removed
    assert len({len(part) for part in blocks}) == len(blocks)
    for part in blocks:
        assert automorphism_count([c for c in T if support(c) <= part]) == 1
    assert automorphism_count(H) == 1
    assert not pure_literals(H)
    original, terminal = Counter(), Counter()
    exhaustive = t == 3
    words = (product((False, True), repeat=k) if exhaustive else
             [tuple(bool((i+j) % 2) for i in range(k)) for j in range(2)]
             + [(False,)*k, (True,)*k])
    for word in words:
        partial = restrict(F, dict(zip(x, word)))
        assert len(components(partial)) == 1 and not pure_literals(partial)
        for selector in (False, True):
            raw = restrict(partial, {w: selector})
            assert frozenset(c for c in raw if len(c) == 3) == T
            binaries = frozenset(c for c in raw if len(c) == 2)
            assert all(len(c) >= 2 for c in raw)
            assert len(binaries) == k + 1
            assert all(frozenset(A[2*i + bit]) in binaries for i, bit in enumerate(word))
            # Every binary is on a pair unique in the original instance.
            original[binaries] += 1
            if not selector:
                assert not pure_literals(raw) and len(components(raw)) == 1
                terminal[binaries] += 1
                continue
            if mode == "pure":
                z, = removed
                assert len(components(raw)) == 1 and pure_literals(raw) == {z}
                reduced = restrict(raw, {z: True})
            else:
                assert not pure_literals(raw)
                assert components(raw) == {frozenset(fixed), frozenset(removed)}
                dropped = raw - H
                assert all(support(c) <= removed for c in dropped)
                assert not restrict(dropped, dict.fromkeys(removed, True))
                reduced = raw - dropped
            assert reduced == H
            terminal[None] += 1
    count = 2 ** k if exhaustive else 4
    assert Counter(original.values()) == {1: 2 * count}
    assert Counter(terminal.values()) == {1: count, count: 1}
    padded = 2**len(removed) * factorial(len(removed))
    if t >= 20:
        assert padded < 2 ** k
    print(f"{mode:<9} t={t:2} k={k:3} N={len(F)//5} clauses={len(F)} "
          f"padded_group={padded} checked={sum(original.values())} "
          f"distinct_before={len(original)} after={len(terminal)} "
          f"exhaustive={exhaustive}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    for size in (3, 4, 20):
        for operation in ("pure", "component"):
            check(size, operation)
