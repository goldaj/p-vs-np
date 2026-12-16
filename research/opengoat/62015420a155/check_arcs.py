"""Check the two-arc construction by direct bridge search on small cubic hosts.

These examples test the construction alone. They do not model the asymptotic
expansion, girth or permutation hypotheses used to locate the cycles.
"""
from itertools import product
from math import isqrt
from check_placements import adjacency, edge, reached


def cycle(vertices):
    return {edge(x, y) for x, y in zip(vertices, vertices[1:] + vertices[:1])}


def opposite_choices(lengths):
    assert all(r >= 4 and r % 2 == 0 for r in lengths)
    q = sum(lengths)
    # A ladder with cyclic ends. Subdivide q rungs to make distinct attachment points.
    deletions = 3 * q // 2 - 2 * len(lengths)
    width = max(q, (deletions ** 2 + 1) // 2)
    B = cycle(list(range(width))) | cycle(list(range(width, 2 * width)))
    B.update((i, i + width) for i in range(q, width))
    offset = 2 * width
    B.update((i + j, i + offset) for i in range(q) for j in (0, width))
    G = set(B)
    G.update((offset + i, offset + q + i) for i in range(q))
    rings = []
    pos = offset + q
    for length in lengths:
        ring = list(range(pos, pos + length))
        rings.append(ring)
        G.update(cycle(ring))
        pos += length
    assert len(adjacency(G)) == pos and all(len(y) == 3 for y in adjacency(G).values())
    assert deletions <= isqrt(pos)
    reference = None
    targets = set()
    for signs in product((1, -1), repeat=len(rings)):
        H = set(B)
        placement = {v: v for v in range(offset + q)}
        for ring, direction in zip(rings, signs):
            half = len(ring) // 2
            arc = [ring[direction * i] for i in range(half + 1)]
            H.update(edge(u, v) for u, v in zip(arc, arc[1:]))
            H.update((v - q, v) for v in (arc[0], arc[-1]))
            placement.update(zip(ring[:half + 1], arc))
        if reference is None:
            reference = H
        assert H <= G and len(G - H) == deletions
        assert set(placement) == set(adjacency(reference))
        assert len(set(placement.values())) == len(placement)
        assert {edge(placement[x], placement[y]) for x, y in reference} == H
        vertices = set(adjacency(H))
        assert reached(adjacency(H), 0) == vertices
        # The omitted vertices are isolated. Test every surviving edge for being a bridge.
        for e in H:
            assert e[1] in reached(adjacency(H - {e}), e[0])
        # Reconnect each omitted vertex by just its own spoke. All restored
        # edges are bridges. Reach this same target by taking only edges
        # on cycles connected to the current large piece.
        assert 2 * len(vertices) > pos
        omitted = set(range(pos)) - vertices
        connected = H | {(v - q, v) for v in omitted}
        assert len(reached(adjacency(connected), 0)) == pos
        assert {e for e in connected if e[1] in reached(
            adjacency(connected - {e}, range(pos)), e[0])} == H
        current = set(G)
        for _ in range(len(G - connected)):
            on_cycles = {e for e in current if e[1] in reached(
                adjacency(current - {e}, range(pos)), e[0])}
            large = reached(adjacency(on_cycles), 0)
            assert vertices <= large
            possible = sorted(e for e in on_cycles - connected if e[0] in large)
            assert possible
            current.remove(possible[0])
        assert current == connected
        targets.add(frozenset(H))
    assert len(targets) == 2 ** len(rings)
    print("order", pos, "cycles", lengths, "deleted", deletions,
          "distinct copies", len(targets))


if __name__ == "__main__":
    for sample in ((6,), (4, 6), (4, 4, 6)):
        opposite_choices(sample)
