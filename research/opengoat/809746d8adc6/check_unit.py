"""Verify the unit-propagation collision on explicit, connected 5N-clause inputs."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb


def instance(k):
    assert k >= 5
    m = 2 * k + 4
    h, z = 1, 2
    v = list(range(3, 3 + m))
    x = list(range(3 + m, 3 + m + k))
    hpart = [(-h if i == 0 else h, v[i], -v[i + 1]) for i in range(m - 1)]
    hpart.append((-v[0], v[2], v[-1]))

    # Three disjoint negative triples force one zero in each group.
    groups = [v[i:i + 3] for i in (4, 7, 10)]
    assert all(len(group) == 3 for group in groups)
    inside = v[4:-1]
    needed = 11 * k + 23
    assert comb(len(inside), 3) >= needed
    fill = [tuple(-i for i in g) for g in groups] + list(product(*groups))
    seen = {frozenset(map(abs, c)) for c in fill}
    assert len(seen) == len(fill) == 30
    for triple in combinations(inside, 3):
        if len(fill) == needed:
            break
        if frozenset(triple) not in seen:
            fill.append(triple)
    assert len(fill) == needed
    H = frozenset(map(frozenset, hpart + fill))
    T = H | {frozenset((z, v[0], v[1])), frozenset((-z, v[0], v[3]))}
    extra = [(x[0], x[1], z)]
    for i, a in enumerate(x):
        extra.extend([(a, z, v[4 + 2 * i]), (-a, z, v[5 + 2 * i])])
    F = T | frozenset(map(frozenset, extra))
    variables = {h, z, *x, *v}
    assert len(variables) == 3 * k + 6
    assert len(F) == 5 * len(variables)
    assert {t for c in F for t in c} == variables | {-i for i in variables}
    assert len({frozenset(map(abs, c)) for c in F}) == len(F)
    assert all(len(set(map(abs, c))) == 3 for c in F)
    pairs = Counter(frozenset(pair) for c in F for pair in combinations(map(abs, c), 2))
    for member in v[4:]:
        assert pairs[frozenset((z, member))] == 1
    return F, T, H, x, v, h, z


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


def check(k):
    F, T, H, x, v, h, z = instance(k)
    aut = automorphism_count(T), automorphism_count(H)
    assert aut == (1, 1)
    raw, terminal = Counter(), Counter()
    for word in product((False, True), repeat=k):
        residual = restrict(F, dict(zip(x, word)))
        assert frozenset(c for c in residual if len(c) == 3) == T
        markers = frozenset(c for c in residual if len(c) == 2)
        assert markers == {frozenset((z, v[4 + 2 * i + bit]))
                           for i, bit in enumerate(word)}
        raw[markers] += 1
        units = [c for c in residual if len(c) == 1]
        assert not any(len(c) == 0 for c in residual)
        if word[:2] == (False, False):
            assert units == [frozenset((z,))]
            result = restrict(residual, {z: True})
            assert result == H | {frozenset((v[0], v[3]))}
            assert all(len(c) >= 2 for c in result)
            terminal["forced"] += 1
        else:
            assert not units
            result = residual
            terminal[markers] += 1
        literals = {a for clause in result for a in clause}
        assert all(-a in literals for a in literals)
        assert not any(frozenset(pair) in result for c in result
                       if len(c) == 3 for pair in combinations(c, 2))
    # The fixed ternary part is rigid on each side, so equality of marker sets
    # decides every match. Forced and unforced supports have different sizes.
    assert Counter(raw.values()) == {1: 2 ** k}
    assert Counter(terminal.values()) == {1: 3 * 2 ** (k - 2), 2 ** (k - 2): 1}
    print(f"k={k} N={3*k+6} clauses={len(F)} groups={aut} "
          f"raw={len(raw)} terminal={len(terminal)} largest={max(terminal.values())}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    for size in range(5, 11):
        check(size)
