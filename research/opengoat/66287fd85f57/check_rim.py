"""An extra private rim decision. Audit port signs and whole residuals."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from random import Random

LINES = ((1, 4, 5), (1, 6, 7), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 5, 6))
PROTECTED = {(2, 0, 5), (4, 0, 4), (3, 3, 1)}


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


def rename(f, morphism):
    return {frozenset((1 if v > 0 else -1)*morphism[abs(v)] for v in c)
            for c in f}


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


def local_models(f, ids):
    ids = sorted(ids)
    for bits in product((0, 1), repeat=len(ids)):
        a = dict(zip(ids, bits))
        if not substitute(f, a):
            yield a


def arity(f):
    return sum(len(c) == 2 for c in f)


def local_check():
    forms = defaultdict(list)
    for k, b in product(range(3, 8), range(2)):
        f = substitute(block(0), {k:b})
        for i, g in enumerate((f, minimal(f))):
            if i and g == f:
                continue
            no_forced_step(g)
            ids = sorted(set(range(1, 8)) - {k})
            q = Counter((a[1], a[2]) for a in local_models(g, ids))
            assert not q[1, 0] and not q[0, 1]
            sig = arity(g), q[0, 0], q[1, 1]
            assert (sig in PROTECTED) == (b == (k != 4))
            assert (sig[0], sig[2], sig[1]) not in PROTECTED or sig not in PROTECTED
            key = frozenset(rename(g, dict(zip(ids, range(1, 7)))))
            forms[key].append((k, b, i, sig))
    assert sum(map(len, forms.values())) == 12
    attempted = hits = double = 0
    for g, sources in forms.items():
        for ends in ((1, 2), (2, 1)):
            for interior in permutations(range(3, 7)):
                for signs in product((-1, 1), repeat=6):
                    perm = dict(enumerate((x*t for x, t in zip(ends+interior, signs)), 1))
                    attempted += len(sources)
                    targets = forms.get(frozenset(rename(g, perm)), ())
                    for k, b, i, sig in sources:
                        for j, c, u, dest in targets:
                            hits += 1
                            assert signs[0] == signs[1]
                            if signs[0] == -1:
                                double += 1
                                assert sig not in PROTECTED
                                assert dest == (sig[0], sig[2], sig[1])
                            else:
                                assert sig == dest
    assert double > 0
    print("Signed maps tested", attempted, "matches", hits, "double flips", double)


def support(c):
    return frozenset(map(abs, c))


def decode(f):
    """No planted labels here. Return charge, number of free chords and phase."""
    paired = {c for c in f if len(c) == 3 and negative(c) in f}
    groups = [part for part in components({support(c) for c in paired})
              if len(part) >= 6]
    owner = {x:i for i, part in enumerate(groups) for x in part}
    internal, external, ports = defaultdict(set), defaultdict(set), defaultdict(set)
    for c in f:
        xs = support(c)
        labels = {owner[x] for x in xs if x in owner}
        if len(labels) >= 2:
            assert len(labels) == len(xs)
            external[xs].add(c)
            for x in xs:
                ports[owner[x]].add(x)
        elif labels:
            assert xs <= owner.keys()
            internal[next(iter(labels))].add(c)
    pol, fixed, damaged = {}, {}, 0
    for i, part in enumerate(groups):
        g = internal[i]
        if len(part) == 7:
            assert len(ports[i]) == 2
            extra, = g - paired
            for x in extra:
                pol[abs(x)] = 1 if x > 0 else -1
            while not part <= pol.keys():
                before = len(pol)
                for c in g & paired:
                    z = {pol[abs(x)]*(1 if x > 0 else -1) for x in c if abs(x) in pol}
                    if z:
                        sign, = z
                        for x in c:
                            pol[abs(x)] = sign*(1 if x > 0 else -1)
                assert len(pol) > before
        else:
            assert len(part) == 6 and len(ports[i]) in (1, 2)
            models = list(local_models(g, part))
            assert models
            if len(ports[i]) == 1:
                x, = ports[i]
                fixed[x], = {a[x] for a in models}
            else:
                damaged += 1
                for x in ports[i]:
                    q = Counter(a[x] for a in models)
                    positive = (arity(g), q[0], q[1]) in PROTECTED
                    opposite = (arity(g), q[1], q[0]) in PROTECTED
                    assert positive != opposite
                    pol[x] = 1 if positive else -1
    assert damaged == 1 and len(fixed) <= 1
    charge = {}
    endpoints = defaultdict(set)
    for xs, clauses in external.items():
        live = xs - fixed.keys()
        for x in live:
            endpoints[owner[x]].add(xs)
        reduced = substitute(clauses, fixed)
        assert len(reduced) == 2**(len(live)-1)
        wrong, = {sum(pol[abs(v)]*v < 0 for v in c) % 2 for c in reduced}
        charge[xs] = 1-wrong
    assert all(len(e) == 2 for e in endpoints.values())
    assert len(endpoints) + len(fixed) == len(groups)
    return charge, set(map(frozenset, endpoints.values())), len(fixed)


def check_graphs(rng):
    tests = Counter()
    for m in (5, 6, 8, 11):
        n = 2*m
        original_f = original(m)
        for k, rank in product(range(3, 8), range(m+1)):
            for half in ((0, 1, 2) if rank else (0,)):
                chosen = rng.sample(range(m), rank)
                fixed = {e:rng.randrange(2) for e in chosen}
                held = chosen[-1] if half else None
                for drop, reduce in product(range(2), repeat=2):
                    pins = {var(n+e, j):b for e, b in fixed.items()
                            for j in (1, 2) if not (e == held and j == half)}
                    pins[var(rng.randrange(n), k)] = int(k != 4)
                    f = substitute(original_f, pins)
                    if drop:
                        detached = {var(n+e, j) for e in chosen if e != held
                                    for j in range(3, 8)}
                        f = {c for c in f if not support(c) <= detached}
                    if reduce:
                        f = minimal(f)
                    labels = list(range(1, 21*m+1))
                    rng.shuffle(labels)
                    mapping = {i:x*rng.choice((-1, 1)) for i, x in enumerate(labels, 1)}
                    charge, links, phase = decode(rename(f, mapping))
                    vertex = []
                    for i in range(n):
                        xs = {var((i-1) % n, 2), var(i, 1), var(n+i % m, 1+i//m)}
                        v = frozenset(abs(mapping[x]) for x in xs if x not in pins)
                        vertex.append(v)
                        assert charge[v] == (int(i == 0) ^ fixed.get(i % m, 0))
                    expected = {frozenset([vertex[i], vertex[(i+1) % n]]) for i in range(n)}
                    expected.update(frozenset([vertex[i], vertex[i+m]])
                                    for i in range(m) if i not in fixed)
                    assert links == expected and phase == bool(half)
                    tests["half" if half else "whole"] += 1
    print("Signed residuals", dict(tests))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    local_check()
    check_graphs(Random(66287))
