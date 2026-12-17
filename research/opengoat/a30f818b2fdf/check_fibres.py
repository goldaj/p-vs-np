"""Fibre and attachment checks for the loose-cycle discussion. Standard Python."""
from collections import Counter, defaultdict
from itertools import permutations, product


def supports(rows):
    return {abs(x) for r in rows for x in r}


def core(rows):
    # Ordered slots, indexed clauses. Tautologies and repetitions stay in place.
    live = tuple(enumerate(rows))
    while True:
        signs = {x for _, row in live for x in row}
        keep = {abs(x) for x in signs if -x in signs}
        nxt = tuple((j, r) for j, r in live if all(abs(x) in keep for x in r))
        if nxt == live:
            return tuple(j for j, _ in live)
        live = nxt


def check_fibres():
    counts = defaultdict(int)
    repeats = 0
    for s in product((-2, -1, 1, 2), repeat=6):
        rows = (s[:3], s[3:])
        inside = core(rows)
        exterior = tuple((j, r) for j, r in enumerate(rows) if j not in inside)
        degrees = tuple(sorted(x for j in inside for x in rows[j]))
        counts[inside, exterior, degrees] += 1
        repeats += any(len(set(map(abs, r))) < 3 for r in rows)
    # Labelled occurrences, even those with identical literal values.
    for (inside, outside, degrees), n in counts.items():
        fibre = Counter(permutations(degrees))
        assert len(fibre) == n and len(set(fibre.values())) == 1
        for perm in fibre:
            rows = dict(outside)
            for k, j in enumerate(inside):
                rows[j] = perm[3*k:3*k+3]
            assert core((rows[0], rows[1])) == inside
    assert sum(counts.values()) == repeats == 4096
    return len(counts)


def cycle(x, attachments):
    return [(v, -x[(i+1) % 3], attachments[i]) for i, v in enumerate(x)]


def example(cross):
    x, y = (1, 2, 3), (4, 5, 6)
    rows = cycle(x, [7, 8, 9]) + cycle(y, [cross, 10, 11])
    for j in range(7, 12):
        triple = (j, 2*j, 2*j+1)
        rows.extend([triple, tuple(-x for x in triple)])
    assert core(rows) == tuple(range(len(rows)))
    assert all(len(set(map(abs, row))) == 3 for row in rows)
    return rows


def branch(rows, literal):
    active = [(i, tuple(x for x in r if x != -literal))
              for i, r in enumerate(rows) if literal not in r]
    assert all(len(r) >= 2 for _, r in active)
    kept = core([r for _, r in active])
    return tuple(active[i] for i in kept)


def main():
    print(check_fibres(), "fibres from 4096 slot strings")
    rows = example(1)
    yes, no = branch(rows, 1), branch(rows, -1)
    assert yes == tuple(enumerate(rows[6:], start=6))
    assert no == ((3, (4, -5)), (4, rows[4]), (5, rows[5])) + yes
    assert 1 in supports(rows[:6]) and 1 not in supports(rows[6:])
    # Y has only degree-two cycle variables even with an attachment in X.
    assert branch(rows, 4) == branch(rows, -4) == tuple(enumerate(rows[:3])) + yes
    print("X split: surviving Y clause counts 0 and 3. Y split: identical exteriors.")


if __name__ == "__main__":
    main()
