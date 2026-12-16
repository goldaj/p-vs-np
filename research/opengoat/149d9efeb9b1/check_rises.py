"""Check both tagged scans, all increments and the lift with free copies."""
from collections import Counter


def schedule(n, r):
    # Generate the order as a concatenation of explicit coordinate ranges.
    core = sorted(((i, j) for i in range(1, n - 2)
                   for j in range(max(i, 2), min(i + r, n - 1))),
                  key=lambda p: (sum(p), p[0]))
    seam = []
    for x in range(r, 0, -1):
        if x == 2:
            seam.append((n - 2, n - 2))
        seam.append((n - x, n - 1))
        seam.extend((n - x, y) for y in range(r - x))
    seam.extend((0, j) for j in range(r))
    seam.append((1, 1))
    return core, seam


def events(n, r):
    up = Counter((1, j) for j in range(2, r))
    up[1, 2] += 1
    up.update((i, i) for i in range(2, r - 1))
    up[n - r, n - 1] += 1
    down = Counter((0, j) for j in range(2, r))
    down.update((n - r + 1 + j, j) for j in range(2, r - 1))
    down[1, 1] += 2
    assert not up.keys() & down.keys()
    assert sum(up.values()) == sum(down.values()) == 2 * r - 3
    return up, down


def backwards(n, r):
    row = {((1, 1), (1, 2))}
    row.update(((i, i+r-1), (i+1, i+1)) for i in range(1, n-r))
    row.update(((i, i+r-1-n), (i, i)) for i in range(n-r+1, n))
    col = {((0, 0), (n-r+1, 0)), ((1, 1), (n-r+2, 1))}
    col.update(((0, j), (1, j)) for j in range(2, r))
    col.update(((j, j), (j-r+2, j+1)) for j in range(r-1, n-1))
    return row, col


def count_changes(scans, order):
    """Count each tagged adjacency at both of its endpoints."""
    where = {v: k for k, v in enumerate(order)}
    assert len(where) == len(order)
    changes = Counter()
    for scan in scans:
        for a, b in zip(scan, scan[1:]):
            if where[a] > where[b]:
                a, b = b, a
            changes[a] += 1
            changes[b] -= 1
    return changes


def lift(full, order):
    # Independent copies receive separate tags. Fill a gap starting
    # at its earlier endpoint after scheduling that endpoint.
    rank = {v: k for k, v in enumerate(order)}
    extras = {v: [] for v in order}
    tagged = []
    for tag, scan in enumerate(full):
        assert scan[0] in rank and scan[-1] in rank
        start = scan[0]
        line, gap = [start], []
        for v in scan[1:]:
            if v in rank:
                if rank[start] < rank[v]:
                    extras[start].extend(gap)
                else:
                    extras[v].extend(reversed(gap))
                start, gap = v, []
                line.append(v)
            else:
                copy = (tag, *v)
                line.append(copy)
                gap.append(copy)
        tagged.append(line)
    placed = [w for v in order for w in (v, *extras[v])]
    assert set(placed) == set(tagged[0]) | set(tagged[1])
    return tagged, placed


def check(n, r, direct=False):
    assert 4 <= r <= n // 2
    full = [[(i, j) for i in range(n) for j in range(n)],
            [(i, j) for j in range(n) for i in range(n)]]
    scans = [[v for v in line if (v[1]-v[0]) % n < r] for line in full]
    core, seam = schedule(n, r)
    order = core + seam
    assert len(order) == n*r and set(scans[0]) == set(scans[1]) == set(order)
    where = {v: k for k, v in enumerate(order)}
    for line, predicted in zip(scans, backwards(n, r)):
        assert {(u, v) for u, v in zip(line, line[1:])
                if where[u] > where[v]} == predicted
    cuts = count_changes(scans, order)
    up, down = events(n, r)
    assert (up.keys() | down.keys()) <= where.keys()
    peak = cost = 0
    done, peaks = set(), []
    for v in order:
        done.add(v)
        assert cuts[v] == 2*(up[v]-down[v])
        cost += cuts[v]
        peak = max(peak, cost)
        if cost == 4*r - 6:
            peaks.append(v)
        if direct:
            assert cost == sum((a in done) != (b in done)
                               for scan in scans
                               for a, b in zip(scan, scan[1:]))
        if v == core[-1]:
            assert peak == cost == 4*r - 8
    assert cost == 0 and peak == 4*r - 6
    assert peaks == seam[:9 + int(r <= 5)]
    assert seam[len(peaks)] == (n - r + 3, 2)
    assert cuts[seam[0]] == 2 and max(cuts[v] for v in seam[1:]) == 0

    # Reverse the actual second scan for the full, independent-copy instance.
    tagged, placed = lift([full[0], full[1][::-1]], order)
    assert len(placed) == 2*n*n - n*r
    full_cuts = count_changes(tagged, placed)
    for v in placed:
        assert full_cuts[v] == (cuts[v] if v in where else 0)
    return 4*r-8, peak, len(placed)


if __name__ == "__main__":
    print("r   n    D   peak   full steps")
    pairs = {(r, n) for r in range(4, 9) for n in (2*r, 2*r+1)}
    for r, n in sorted(pairs):
        d, peak, steps = check(n, r, True)
        print(f"{r:1} {n:3} {d:4} {peak:6} {steps:12}")
    count = prefixes = 0
    for r in range(4, 25):
        for n in sorted({*range(2*r, 2*r+10), 3*r, 4*r, 8*r}):
            _, _, steps = check(n, r)
            count += 1
            prefixes += steps + 1
    print(count, "grids and", prefixes, "full prefixes checked")
