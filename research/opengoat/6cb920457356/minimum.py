"""Exhaust all balanced m=5 cores for the already-used parent-edge criterion."""
from collections import Counter
from itertools import combinations, product


def search(m=5):
    """Enumerate every chronological choice of parents, allowing repetitions."""
    # Colour codes A=0, B=1, C=2.
    colour = [0, 0, 1]
    label = [1, 0, 0]
    count = [2, 1, 0]
    edges = [0] * (3 * m)
    choices = [[] for _ in range(6)]
    bases = set()
    stats = Counter()

    def visit():
        n = len(colour)
        stats["visited"] += 1
        # A missing type needs at least one future tip of its colour.
        for c in range(3):
            missing = int(not choices[2*c]) + int(not choices[2*c+1])
            if missing > m - count[c]:
                stats["pruned"] += 1
                return
        if n == 3*m:
            stats["full"] += 1
            for selection in product(*choices):
                if len({v for pair in selection for v in pair}) == 12:
                    raise ValueError(("smaller witness", selection, colour, label))
            return

        for x, y in combinations(range(n), 2):
            if colour[x] == colour[y]:
                continue
            c = 3 - colour[x] - colour[y]
            if count[c] == m:
                continue
            fresh = (x, y) not in bases
            if fresh and ((edges[x] >> y) & 1 or edges[x] & edges[y]):
                continue
            z = -label[x] - label[y]
            old_x, old_y = edges[x], edges[y]
            edges[x] |= (1 << n) | (1 << y)
            edges[y] |= (1 << n) | (1 << x)
            edges[n] = (1 << x) | (1 << y)
            if fresh:
                bases.add((x, y))
                if z in (0, 1):
                    choices[2*c+z].append((x, y))
            colour.append(c)
            count[c] += 1
            label.append(z)
            visit()
            label.pop()
            count[c] -= 1
            colour.pop()
            if fresh:
                bases.remove((x, y))
                if z in (0, 1):
                    choices[2*c+z].pop()
            edges[x], edges[y], edges[n] = old_x, old_y, 0

    visit()
    return stats


if __name__ == "__main__":
    result = search()
    print("m=5, recursive calls", result["visited"], "pruned", result["pruned"])
    print("Full sequences with all six base types", result["full"])
    print("No six pairwise disjoint bases at m=5.")
