"""Direct regression test on 88 finite joins, separate from the general proof."""
from collections import Counter
from itertools import combinations
from prefix import SEEDS, require, schedule

# Each phase and its exchange, for both leading and both second-place classes.
CLASSES = (("4123", "2141"), ("4121", "2341"), ("1342", "4531"), ("3145", "4213"))


def check(switches, even, odd, stop=32):
    steps = list(schedule(switches))
    for k in range(10, stop):
        a, b, c, d = (even, odd)[k % 2]
        steps.extend([
            (f"C{k}", f"A{k-a}", f"B{k-b}"),
            (f"B{k}", f"A{k-c}", f"C{k-d}"),
            (f"A{k}", f"B{k}", f"C{k}"),
        ])
    vertices = list(SEEDS) + [step[0] for step in steps]
    rank = {v: i for i, v in enumerate(vertices)}
    require(len(rank) == len(vertices) == 3 * stop, "balance or duplicate vertex")
    prescribed = {frozenset(s) for s in steps}
    edges = Counter(frozenset(e) for s in steps for e in combinations(s, 2))

    # Enumerate rainbow triangles in the final graph, ignoring insertion order.
    actual = set()
    for i in range(stop):
        for j in range(stop):
            a, b = f"A{i}", f"B{j}"
            if frozenset((a, b)) not in edges:
                continue
            for k in range(stop):
                c = f"C{k}"
                if frozenset((a, c)) in edges and frozenset((b, c)) in edges:
                    actual.add(frozenset((a, b, c)))
    require(actual == prescribed, ("unexpected triangles", actual ^ prescribed))
    for tip, x, y in steps:
        require(rank[tip] > max(rank[x], rank[y]), ("tip order", tip))
        for v in (x, y):
            require(edges[frozenset((tip, v))] == 1, ("shared tip edge", tip, v))


if __name__ == "__main__":
    inputs = [set()] + [{("A", i), (c, i)} for i in range(1, 6) for c in "BC"]
    count = 0
    for x, y in CLASSES:
        for first, second in ((x, y), (y, x)):
            for switches in inputs:
                check(switches, tuple(map(int, first)), tuple(map(int, second)))
                count += 1
    print(count, "joins checked through block 31, with 32 vertices per colour.")
