"""Reproduce the constants and a finite signed deletion collision.

The random fixture illustrates the construction. The probability proof is
independent of this sample. Only the Python standard library is needed.
"""
from collections import deque
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random


def constants():
    # Intersection of two uniform triples has mean 9/n and second moment <= 27/n.
    for n in range(3, 201):
        ways = [comb(3, j) * comb(n - 3, 3 - j) for j in range(4)]
        mean = F(sum(j * count for j, count in enumerate(ways)), comb(n, 3))
        second = F(sum(j*j * count for j, count in enumerate(ways)), comb(n, 3))
        assert mean == F(9, n) and second <= F(27, n)
        assert 15*n + 2*comb(5*n, 2)*mean == 240*n - 45
        assert 4*comb(5*n, 2)*(second - mean**2) <= 1350*n
    hit = 1 - F(9, 10)**3
    assert 1 - hit/2 < F(173, 200)
    assert 40 * F(11, 10)**10 * F(173, 200)**50 < F(4, 5)**10
    beta = F(7, 10) - F(250, 60**2)
    assert beta > F(63, 100)
    assert beta**2 / 1001 > F(1, 2600) > F(2, 50*121)


def peel(edges, incident):
    """Strip the degree-below-three vertices using clause multiplicities."""
    degree = list(map(len, incident))
    active = [True] * len(edges)
    core = set(range(len(incident)))
    pending = deque(v for v in core if degree[v] < 3)
    while pending:
        v = pending.popleft()
        if v not in core:
            continue
        core.remove(v)
        for j in incident[v]:
            if active[j]:
                active[j] = False
                for u in edges[j][:3]:
                    degree[u] -= 1
                    if degree[u] == 2:
                        pending.append(u)
    assert all(degree[v] >= 3 for v in core)
    assert len(edges) - sum(active) <= 2 * (len(incident) - len(core))
    return core


def example(n=20000, seed=20261216):
    rng = Random(seed)
    universe = range(n)
    edges = [(*sorted(rng.sample(universe, 3)), rng.randrange(8))
             for _ in range(5*n)]
    # The last field codes the signs of the three ordered literals.
    incident = [[] for _ in universe]
    for j, (a, b, c, _) in enumerate(edges):
        for v in (a, b, c):
            incident[v].append(j)
    core = peel(edges, incident)
    mass = sum(len(x)**2 for x in incident)
    assert mass <= 250*n and 10*len(core) > 9*n

    d = 19*n // 1000
    h = d // 121
    centers, covered, blockers = [], set(), set()
    for v in sorted(core):
        if len(incident[v]) > 60:
            continue
        star = {v}
        hits = set()
        for j in incident[v]:
            other = set(edges[j][:3]) - {v}
            if not other & core:
                break
            hits.add(min(other & core))
            star.update(other)
        else:
            if star.isdisjoint(covered):
                covered.update(star)
                blockers.update(hits)
                centers.append(v)
        if len(centers) == 2*h:
            break

    assert len(centers) == 2*h and len(blockers) <= 120*h
    pad = sorted(core - blockers - set(centers))[:d - h - len(blockers)]
    fixed = blockers.union(pad)
    assert len(fixed) + h == d

    def trace(deleted):
        return [edge for edge in edges if all(v not in deleted for v in edge[:3])]

    reference = trace(fixed)
    assert all(set(centers).isdisjoint(e[:3]) for e in reference)
    seen = set()
    for removed in combinations(centers, h):
        deleted = fixed.union(removed)
        assert len(deleted) == d and deleted <= core
        assert trace(deleted) == reference  # entire signed list, in order
        seen.add(frozenset(deleted))
    assert len(seen) == comb(2*h, h)
    print(f"n={n} core={len(core)} degree_square_sum={mass}")
    print(f"d={d} centers={2*h} blockers={len(blockers)} padding={len(pad)}")
    print(f"{len(seen)} deletion sets with the same {len(reference)} signed triples")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    constants()
    example()
