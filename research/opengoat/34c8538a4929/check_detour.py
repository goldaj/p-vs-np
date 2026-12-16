"""Audit both equality children on a two-edge detour, including forced ports.

Run with assertions enabled in this directory. The cases cover all local
degrees, charges and orientations on the triangle and all external port
orientations. A private triangle completes each outward edge without leaves.
"""
from collections import Counter
from itertools import product

from check_cycles import (
    assign, bit, block, complement, component, encode, incidences, literal,
    saturate, stable, support,
)


def triangle(orientation, extra):
    """The shortcut is edge 0. Its detour is 0--2--1 via edges 1 and 2."""
    edges = {}
    for e, uv in enumerate(((0, 1), (0, 2), (2, 1))):
        edges[e] = uv[::-1] if orientation[e] else uv
    for v, side in enumerate(extra):
        if not side:
            continue
        a = 3 + 3*v
        for pair in [(v, a) if side == 1 else (a, v),
                     (a, a+1), (a+1, a+2), (a+2, a)]:
            edges[len(edges)] = pair
    return edges


def expected_lines(e, port, value):
    """A pinned port leaves two signed binaries and four intact pairs."""
    if port == bit(e, 1):
        short, untouched = [(4, 5), (6, 7)], [(2, 4, 6), (2, 5, 7)]
    else:
        assert port == bit(e, 2)
        short, untouched = [(4, 6), (5, 7)], [(1, 4, 5), (1, 6, 7)]
    intact = untouched + [(3, 4, 7), (3, 5, 6)]
    return {frozenset(literal(bit(e, i), 1-value) for i in pair)
            for pair in short} | {
        frozenset(sign*bit(e, i) for i in line)
        for line in intact for sign in (-1, 1)
    }


def children(edges, charges):
    adj = incidences(edges)
    raw = encode(edges, charges)
    stable(raw)
    active, trails, models = [], [], []
    for t in (0, 1):
        f = raw
        trail = []
        for j, v in enumerate(edges[0], 1):
            port = bit(0, j)
            assert port in support(f)
            f, units = saturate(assign(f, literal(port, t)))
            if len(adj[v]) == 2:
                (e, p), = [(a, b) for a, b in adj[v] if a != 0]
                value = charges[v] ^ t
                assert units == (literal(p, value),)
                local = {c for c in f if all(abs(x) in block(e) for x in c)}
                assert local == expected_lines(e, p, value)
            else:
                assert len(adj[v]) == 3 and not units
            trail.extend(units)
            stable(f)
        private = component(f, bit(0, 3))
        rest = f - private
        assert support(private) == block(0) - {1, 2}
        model = {literal(bit(0, i), t if i == 3 else 1-t) for i in range(3, 8)}
        assert all(c & model for c in private)
        assert not support(rest) & (block(0) | {abs(x) for x in trail})
        assert all(p in support(rest) for e, p in adj[2] if e in (1, 2))
        assert component(rest, bit(1, 3)) == rest
        active.append(rest)
        trails.append(trail)
        models.append(model)
    assert trails[1] == [-p for p in trails[0]]
    assert models[1] == {-p for p in models[0]}
    assert support(active[0]) == support(active[1])
    flips = (block(1) | block(2)) & support(active[1])
    assert len(flips) == 14 - len(trails[1])
    assert complement(active[1], flips) == active[0]
    return len(trails[0])


def main():
    counts = Counter()
    for orientation in product((0, 1), repeat=3):
        for extra in product(range(3), repeat=3):
            edges = triangle(orientation, extra)
            for local in product((0, 1), repeat=3):
                charges = dict.fromkeys(incidences(edges), 0)
                charges.update(enumerate(local))
                if not any(extra) and sum(local) % 2 == 0:
                    continue
                if any(extra):
                    charges[max(charges)] = 1 - sum(local) % 2
                assert sum(charges.values()) % 2
                counts[children(edges, charges)] += 1
    assert counts == {0: 768, 1: 768, 2: 160}
    print("Paired residuals by number of forced ports", sorted(counts.items()))


if __name__ == "__main__":
    main()
