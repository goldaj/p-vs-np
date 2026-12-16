"""Exact residual audit. Requires only Python's standard library."""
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


def residual(w):
    m = len(w)
    n = 2*m
    pins = {var(n+i, j): b for i, b in enumerate(w) for j in (1, 2)}
    whole = substitute(original(m), pins)
    # Check that all discarded clauses are private and satisfied together.
    f = {c for c in whole if all(abs(x) <= 7*n for x in c)}
    assert all(all(abs(x) > 7*n for x in c) for c in whole-f)
    model = {var(n+i, j): (b if j == 3 else 1-b)
             for i, b in enumerate(w) for j in range(3, 8)}
    assert not substitute(whole-f, model)
    no_forced_step(f)
    assert f == minimal(f)
    return f


def rename(f, morphism):
    return {frozenset((1 if v > 0 else -1)*morphism[abs(v)] for v in c)
            for c in f}


def lift(n, shift, sign):
    # Cycle block e is oriented from e to e+1 in the generator.
    return {var(e, j): var((shift+sign*e-(sign == -1)) % n,
                           j if sign == 1 else SWAP[j])
            for e in range(n) for j in range(1, 8)}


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


def decode(f):
    """Use only the received signed clauses, including hidden orientation."""
    pairs = {c for c in f if len(c) == 3 and negative(c) in f}
    lines = {frozenset(map(abs, c)) for c in pairs}
    blocks = list(components(lines))
    assert all(len(b) == 7 for b in blocks)
    owner = {x: j for j, b in enumerate(blocks) for x in b}
    # A sign on any variable of an intact block is determined by the
    # decoration and the requirement that a paired triple be monochrome
    # in the restored sign convention.
    polarity = {}
    for c in f - pairs:
        if len(c) == 3:
            for v in c:
                polarity[abs(v)] = 1 if v > 0 else -1
    while len(polarity) < len(owner):
        old = len(polarity)
        for c in pairs:
            known = {polarity[abs(v)] * (1 if v > 0 else -1)
                     for v in c if abs(v) in polarity}
            if known:
                assert len(known) == 1
                s = known.pop()
                for v in c:
                    polarity[abs(v)] = s * (1 if v > 0 else -1)
        assert old < len(polarity)
    neighbours = defaultdict(dict)
    for c in f:
        if len(c) == 2:
            assert negative(c) in f
            x, y = c
            e, g = owner[abs(x)], owner[abs(y)]
            assert e != g
            # Same signs forbid equal values, hence impose XOR one.
            bit = int(x*polarity[abs(x)] * y*polarity[abs(y)] > 0)
            neighbours[e][g] = neighbours[g][e] = bit
    assert len(neighbours) == len(blocks)
    assert all(len(a) == 2 for a in neighbours.values())
    prev, cur, out, used = -1, 0, [], set()
    while cur not in used:
        used.add(cur)
        nxt = min(set(neighbours[cur]) - {prev})
        out.append(neighbours[cur][nxt])
        prev, cur = cur, nxt
    assert cur == 0 and len(out) == len(blocks)
    return canonical(out)


def main():
    local_audit()
    rng = Random(48621)
    for m in range(5, 11):
        n = 2*m
        groups = defaultdict(list)
        for word in product((0, 1), repeat=m):
            f = residual(word)
            assert len(f) == 15*n
            charges = (1-word[0],) + word[1:] + word
            key = canonical(charges)
            # Shuffle variables and switch literal signs independently.
            perm = list(range(1, 7*n+1))
            rng.shuffle(perm)
            change = {i: x*rng.choice((-1, 1)) for i, x in enumerate(perm, 1)}
            assert decode(rename(f, change)) == key
            groups[key].append(word)
            for shift in (0, m):
                for sign in (-1, 1):
                    target = (word[0] ^ int(shift == m),) + word[1:][::sign]
                    assert rename(f, lift(n, shift, sign)) == residual(target)
        pal = 2**(m//2)
        counts = Counter(map(len, groups.values()))
        assert counts == {2: pal, 4: (2**(m-1)-pal)//2}
        print('m', m, 'words', 2**m, 'classes', len(groups),
              'size two', counts[2], 'size four', counts[4])


if __name__ == '__main__':
    main()
