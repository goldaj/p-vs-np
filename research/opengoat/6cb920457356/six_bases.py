"""Verify the six disjoint parent edges and all binary extensions using integers."""
from collections import Counter
from itertools import product

SEEDS = (("A0", 1), ("A1", 0), ("B0", 0))
STEPS = (
    ("C0", "A0", "B0"), ("C1", "A0", "B0"), ("C2", "A0", "B0"),
    ("B1", "A1", "C0"), ("B2", "A1", "C0"), ("B3", "A1", "C0"),
    ("A2", "B1", "C1"), ("A3", "B1", "C1"), ("C3", "A2", "B2"),
    ("B4", "A0", "C3"), ("C4", "A3", "B4"), ("A4", "B2", "C4"),
    ("C5", "A4", "B0"), ("B5", "A1", "C5"), ("A5", "B5", "C4"),
)
# Entries are indexed by the colour of the new tip and its requested bit.
PAIRS = {
    "A": (("B1", "C1"), ("B5", "C4")),
    "B": (("A0", "C3"), ("A1", "C0")),
    "C": (("A3", "B4"), ("A4", "B0")),
}
EXPOSED = tuple(c + str(i) for i in range(6, 11) for c in "CBA")


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def audit(steps, m):
    """Build the whole graph before testing triangles and shared edges."""
    labels = dict(SEEDS)
    neighbours = {x: set() for x in labels}
    prescribed = set()
    for tip, x, y in steps:
        require(x in labels and y in labels and tip not in labels, (tip, x, y))
        require(len({x[0], y[0], tip[0]}) == 3, (tip, x, y))
        labels[tip] = -labels[x] - labels[y]
        neighbours[tip] = {x, y}
        neighbours[x].update((y, tip))
        neighbours[y].update((x, tip))
        prescribed.add(tuple(sorted((tip, x, y))))
    require(Counter(v[0] for v in labels) == {"A": m, "B": m, "C": m}, "unbalanced")
    require(len(prescribed) == 3*m - 3, "charge count")

    triangles = {(a, b, c)
                 for a in labels if a[0] == "A"
                 for b in neighbours[a] if b[0] == "B"
                 for c in neighbours[a] & neighbours[b]}
    require(triangles == prescribed, ("triangle mismatch", triangles ^ prescribed))
    for tip, x, y in steps:
        require(neighbours[tip] & neighbours[x] == {y}, ("reused tip edge", tip, x))
        require(neighbours[tip] & neighbours[y] == {x}, ("reused tip edge", tip, y))
    return labels, neighbours


def verify_core():
    labels, neighbours = audit(STEPS, 6)
    used = set()
    for colour in "ABC":
        for bit, (x, y) in enumerate(PAIRS[colour]):
            require(x not in used and y not in used, ("overlap", x, y))
            used.update((x, y))
            require(any(t[0] == colour and {i, j} == {x, y} for t, i, j in STEPS), "base")
            require(-labels[x] - labels[y] == bit, ("bit", colour, bit))
    require(len(used) == 12, "endpoint count")
    return sum(map(len, neighbours.values())) // 2


def verify_extension(bits):
    extra = tuple((tip, *PAIRS[tip[0]][bit]) for tip, bit in zip(EXPOSED, bits))
    labels, neighbours = audit(STEPS + extra, 11)
    require(tuple(labels[v] for v in EXPOSED) == bits, "wrong word")
    exposed = set(EXPOSED)
    for v, ns in neighbours.items():
        seen = ns & exposed
        if v in exposed:
            require(not seen, ("internal edge", v))
        else:
            require(len({u[0] for u in seen}) <= 1, ("multiple colours", v))


if __name__ == "__main__":
    print("Core:", verify_core(), "edges, 15 prescribed triangles, 12 distinct base endpoints.")
    for word in product((0, 1), repeat=15):
        verify_extension(word)
    print("All 32768 words passed at m=11, with exactly 30 triangles each.")
