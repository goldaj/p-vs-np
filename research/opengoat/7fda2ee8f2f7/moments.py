"""Exact local S3 moment test and reconstruction, with a facet audit.

Use integers or Fraction for all moments. The keys are sorted zero-based
tuples. Outputs are partitions encoded by restricted growth strings, with
zero weights omitted. A graph restriction amounts to zero edge moments.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import gcd

V = (0, 1, 2, 3)
E = tuple(combinations(V, 2))
T = tuple(combinations(V, 3))
OPP = ((E[0], E[5]), (E[1], E[4]), (E[2], E[3]))
KEYS = E + T


def canonical(colours):
    labels = {}
    return tuple(labels.setdefault(c, len(labels)) for c in colours)


PARTS = sorted({canonical(c) for c in product(range(3), repeat=4)})


def vertex(part):
    return {k: int(len({part[i] for i in k}) == 1) for k in KEYS}


VERTICES = {p: vertex(p) for p in PARTS}


def moments(weights):
    return {k: sum(w * VERTICES[p][k] for p, w in weights.items()) for k in KEYS}


def params(m):
    a = {e: m[e] - sum(m[t] for t in T if set(e) <= set(t)) for e in E}
    b = sum(m[e] for e in E) - 2*sum(m[t] for t in T) - 1
    return a, b


def slacks(m):
    """The forty affine forms in the description, before redundancy checks."""
    a, b = params(m)
    for t in T:
        yield 'nonnegative', t, m[t]
        for e in E:
            kind = 'inside' if set(e) <= set(t) else 'cross'
            yield kind, (e, t), a[e] + m[t]
        yield 'total', t, b + 3*m[t]
    for cut in product(*OPP):
        kind = 'star' if len(set().union(*cut)) == 4 else 'triangle'
        yield kind, cut, sum(a[e] for e in cut) - b


def partition(*blocks):
    colours = list(V)
    for s in blocks:
        for i in s:
            colours[i] = s[0]
    return canonical(colours)


def reconstruct(m, edges=()):
    """Return one rational solution, or None if the specification is infeasible."""
    if set(m) != set(KEYS) or not all(isinstance(v, (int, Q)) for v in m.values()):
        raise ValueError('supply the six pair and four triple moments as int or Fraction')
    if any(m[tuple(sorted(e))] for e in edges):
        return None
    a, b = params(m)
    z = min(m[t] for t in T)
    left = b + 3*z
    if z < 0 or left < 0:
        return None
    w = {partition(V): z}
    for t in T:
        w[partition(t)] = m[t] - z
    for e, f in OPP:
        cap = z + min(a[e], a[f])
        if cap < 0:
            return None
        d = min(left, cap)
        left -= d
        w[partition(e, f)] = d
        for g in (e, f):
            w[partition(g)] = z + a[g] - d
    if left:
        return None
    assert set(w) == set(PARTS)
    assert min(w.values()) >= 0 and sum(w.values()) == 1 and moments(w) == m
    return {p: x for p, x in w.items() if x}


def rank(rows):
    """Fraction-free elimination over Q."""
    basis = {}
    for row in rows:
        v = tuple(row)
        for i in range(len(v)):
            if v[i] == 0:
                continue
            if i not in basis:
                basis[i] = v
                break
            u = basis[i]
            w = tuple(u[i]*x - v[i]*y for x, y in zip(v, u))
            g = gcd(*w) or 1
            v = tuple(x // g for x in w)
    return len(basis)


def audit():
    assert len(PARTS) == 14
    vectors = [(1,) + tuple(m[k] for k in KEYS) for m in VERTICES.values()]
    assert rank(vectors) == 11
    evaluations = [list(slacks(m)) for m in VERTICES.values()]
    assert all(len(s) == 40 for s in evaluations)
    counts, faces = Counter(), set()
    for col in zip(*evaluations):
        name, key, _ = col[0]
        assert all((n, k) == (name, key) and s >= 0 for n, k, s in col)
        tight = tuple(i for i, (_, _, s) in enumerate(col) if s == 0)
        r = rank(vectors[i] for i in tight)
        counts[name, r-1] += 1
        if r == 10:
            assert tight not in faces
            faces.add(tight)
    print('facet counts by type and tight affine dimension', sorted(counts.items()))
    print('distinct facets', len(faces))
    for mask in range(64):
        edges = [e for i, e in enumerate(E) if (mask >> i) & 1]
        for p, m in VERTICES.items():
            w = reconstruct(m, edges)
            assert (w is None) == any(p[i] == p[j] for i, j in edges)
            if w is not None:
                assert w == {p: 1}
    zero = {k: 0 for k in KEYS}
    assert reconstruct(zero) is None
    print('64 graphs x 14 partition vertices checked, all-zero edgeless vector rejected')
    tested, unique = 0, set()
    for entries in combinations_with_replacement(PARTS, 4):
        m = moments({p: Q(n, 4) for p, n in Counter(entries).items()})
        w = reconstruct(m)
        assert w and all((4*x).denominator == 1 for x in w.values())
        tested += 1
        unique.add(tuple(m.values()))
    print('quarter-grid distributions', tested, 'distinct moment vectors', len(unique))


if __name__ == '__main__':
    audit()
