"""Balanced charged prefixes for OpenGoat 1fdaf2ddbda1. Standard library only."""
import csv
from itertools import product
from pathlib import Path

SEEDS = {"A0": 1, "A1": 0, "B0": 0}
# Entries are (new tip, first parent, second parent), in chronological order.
CORE = (
    ("C0", "A0", "B0"), ("B1", "A1", "C0"), ("C1", "A0", "B0"),
    ("A2", "B1", "C1"), ("B2", "A1", "C0"), ("C2", "A2", "B2"),
    ("A3", "B0", "C2"), ("A4", "B0", "C2"), ("C3", "A2", "B2"),
    ("B3", "A1", "C0"), ("B4", "A1", "C0"), ("C4", "A0", "B0"),
)
# Options 0 and 1 for the last five tips of each colour.
PARENTS = {
    "A": (("B1", "C1"), ("B0", "C2")),
    "B": (("A1", "C0"), ("A3", "C3")),
    "C": (("A2", "B2"), ("A4", "B3")),
}
SLOTS = tuple((colour, lag) for colour in "ABC" for lag in range(1, 6))
OPTIONS = {"A": (0, 1), "B": (1, 0), "C": (-1, -2)}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def vertex(slot):
    colour, lag = slot
    return colour + str(10 - lag)


def schedule(switches):
    """Build the core and the exposed history, with block 10 next."""
    yield from CORE
    for t in range(5, 10):
        for colour in "CBA":
            use_second = (colour, 10 - t) in switches
            yield colour + str(t), *PARENTS[colour][use_second]


def inspect(switches):
    """Check all triangles in the completed graph, including late base edges."""
    labels = SEEDS.copy()
    parents = {}
    neighbours = {v: set() for v in SEEDS}
    for v, x, y in schedule(switches):
        require(v not in labels and x in labels and y in labels, (v, x, y))
        require(len({v[0], x[0], y[0]}) == 3, (v, x, y))
        labels[v] = -labels[x] - labels[y]
        parents[v] = {x, y}
        neighbours[v] = {x, y}
        neighbours[x].update((v, y))
        neighbours[y].update((v, x))

    require(len(labels) == 30 and len(parents) == 27, "size or charge count")
    require(set(labels) == {s + str(i) for s in "ABC" for i in range(10)}, "balance")
    earlier = set()
    for v in labels:
        # Count each triangle at its latest vertex, in the final edge set.
        lower = neighbours[v] & earlier
        pairs = [(x, y) for x in lower for y in lower & neighbours[x] if x < y]
        if v in SEEDS:
            require(not pairs, ("seed charged", v))
        else:
            require(len(pairs) == 1 and set(pairs[0]) == parents[v], ("extra triangle", v))
            for x in parents[v]:
                # A tip edge must have only the prescribed third vertex.
                require(len(neighbours[v] & neighbours[x]) == 1, ("shared tip edge", v, x))
        earlier.add(v)

    history = {vertex(slot) for slot in SLOTS}
    for v in history:
        require(not (neighbours[v] & history), ("internal history edge", v))
    for v in labels.keys() - history:
        seen = {x[0] for x in neighbours[v] & history}
        require(len(seen) <= 1, ("cross-colour neighbour", v))
    for slot in SLOTS:
        expected = OPTIONS[slot[0]][slot in switches]
        require(labels[vertex(slot)] == expected, ("wrong label", slot))
    return labels, neighbours


def boundary_check(neighbours):
    """Check both possible types of old-old bases for the first five tail blocks."""
    checked = 0
    for t in range(10, 15):
        for a, b in product(range(1, 6), repeat=2):
            if t - a >= 10 or t - b >= 10:
                continue
            for other in "BC":
                x, y = "A" + str(t - a), other + str(t - b)
                require(y not in neighbours[x], ("old edge", x, y))
                require(not neighbours[x] & neighbours[y], ("common neighbour", x, y))
                checked += 1
    return checked


def differences():
    """Each alternative changes one reduced coordinate and compensates in A."""
    baseline, graph = inspect(set())
    checked = boundary_check(graph)
    inputs = [("base", set())]
    for colour in "BC":
        for lag in range(1, 6):
            inputs.append((colour + str(lag), {("A", lag), (colour, lag)}))

    for name, switches in inputs:
        labels, graph = inspect(switches)
        require(boundary_check(graph) == checked == 110, "boundary comparisons")
        values = tuple(labels[vertex(s)] for s in SLOTS)
        for i in range(5):
            require(values[i] + values[i+5] + values[i+10] == 0, (name, i))
        changed = {s: labels[vertex(s)] - baseline[vertex(s)] for s in SLOTS
                   if labels[vertex(s)] != baseline[vertex(s)]}
        require(changed == {s: (1 if s[0] == "A" else -1) for s in switches}, name)
        yield (name, *values)


def main():
    rows = list(differences())
    with Path(__file__).with_name("prefixes.csv").open("w", newline="", encoding="utf-8") as file:
        out = csv.writer(file, lineterminator="\n")
        out.writerow(["case", *(f"{colour}_lag_{lag}" for colour, lag in SLOTS)])
        out.writerows(rows)
    print("10 reduced unit differences from 11 prefixes. All 1210 boundary comparisons passed.")
    for word in product((False, True), repeat=15):
        inspect({s for s, bit in zip(SLOTS, word) if bit})
    print("Checked all 32768 choices of the 15 exposed labels and the separation condition.")


if __name__ == "__main__":
    main()
