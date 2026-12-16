"""Verify the cyclic-band proof against ordinary retained scans. Python 3."""
from collections import Counter, defaultdict


def schedule(n, r, row):
    N = n * r
    if r == 2:
        return list(row)
    if r == 3:
        ranks = [*range(4, N - 6), N - 5, N - 4, N - 6,
                 N - 1, N - 3, N - 2, 0, 1, 2, 3]
        return [row[i] for i in ranks]

    def key(v):
        i, j = v
        if i == 0:
            return 1, 0, j
        if j == n - 1:
            return 1, i - n, -1
        if v == (n - 2, n - 2):
            return 1, -2, -2
        if v == (1, 1):
            return 1, 1, 1
        if i > j:
            return 1, i - n, j
        return 0, i + j, i

    return sorted(row, key=key)


def check(n, r):
    assert 2 <= r <= n // 2
    m, b = n - 1, r - 2
    cells = {(i, (i + d) % n) for i in range(n) for d in range(r)}
    row = sorted(cells)
    col = sorted(cells, key=lambda x: (x[1], x[0]))
    rr, cc = ({x: i for i, x in enumerate(scan)} for scan in (row, col))
    used = Counter()
    adj = defaultdict(list)
    for scan in (row, col):
        for x, y in zip(scan, scan[1:]):
            adj[x].append(y)
            adj[y].append(x)
    cycles = {}
    membership = defaultdict(list)
    for i in range(m):
        a, t, e = (i, i), (i, i + 1), (i + 1, i + 1)
        assert rr[a] + 1 == rr[t] and cc[t] + 1 == cc[e]
        # All tags are named in the forward orientation, even on a reversed arc.
        for kind, scan, start, end, closure in (
                ("R", row, rr[t], rr[e], ("C", cc[t])),
                ("C", col, cc[a], cc[t], ("R", rr[a]))):
            verts = scan[start:end + 1]
            assert len(verts) >= 2
            idx = (kind, i)
            cycles[idx] = set(verts)
            for x in verts:
                membership[x].append(idx)
            used.update((kind, k) for k in range(start, end))
            used[closure] += 1
    assert used == Counter((kind, k) for kind in "RC" for k in range(n * r - 1))
    for x, y in cells:
        expected = set()
        i = x if x < y else x - 1
        j = y if x >= y else y - 1
        if 0 <= i < m:
            expected.add(("R", i))
        if 0 <= j < m:
            expected.add(("C", j))
        assert set(membership[x, y]) == expected
    for i in range(m):
        for d in range(b + 2):
            if d == b + 1 and i + d < m:
                continue
            j = (i + d) % m
            witness = (i, j + 1) if i <= j else (i + 1, j)
            assert witness in cycles["R", i] and witness in cycles["C", j]

    order = schedule(n, r, row)
    assert len(order) == len(cells) and set(order) == cells
    # Update the literal scan cut independently of the cycle counts.
    active = Counter()
    seen = set()
    cost = peak = mixed = max_mixed = 0
    trace = []
    for x in order:
        add = len(adj[x]) - 2 * sum(y in seen for y in adj[x])
        seen.add(x)
        cost += add
        trace.append(cost)
        peak = max(peak, cost)
        for k in membership[x]:
            mixed += not active[k]
            active[k] += 1
            mixed -= active[k] == len(cycles[k])
        assert cost >= 2 * mixed
        max_mixed = max(max_mixed, mixed)
        if r >= 4:
            i, j = x
            in_D = 1 <= i <= n - 3 and 2 <= j <= n - 2 and 0 <= j - i < r
            if in_D:
                assert add >= 0 and cost <= 4 * b
            elif x == (n - r, n - 1):
                assert add == 2 and cost == 4 * b + 2
            else:
                assert add <= 0
    assert cost == mixed == 0
    if r == 2:
        assert trace == [2] + [4] * (2 * n - 3) + [2, 0]
    elif r == 3:
        expected = [6 if k % 3 == 2 else 4 for k in range(4, 3 * n - 6)]
        assert trace == expected + [6] * 8 + [4, 0]
    assert peak == (4 if r == 2 else 4 * r - 6)
    if r >= 3:
        assert max_mixed == 2 * b + 1
    return n * r


def all_gaps():
    """All disjoint pairs of index sets, not just ones realized by schedules."""
    pairs = tight = 0
    for m in range(5, 13):
        full = (1 << m) - 1
        for b in range(1, (m - 3) // 2 + 1):
            for I in range(1, full):
                adj = I
                for d in range(1, b + 1):
                    adj |= ((I << d) & full) | (I >> (m - d))
                adj |= I >> (m - b - 1)
                free = full ^ adj
                Z = free
                while Z:
                    pairs += 1
                    omitted = full ^ (I | Z)
                    assert omitted.bit_count() >= b
                    if omitted.bit_count() == b:
                        tight += 1
                        assert not (omitted & (1 | (1 << (m - 1))))
                    Z = (Z - 1) & free
    return pairs, tight


if __name__ == "__main__":
    cases = {(n, r) for n in range(4, 65) for r in range(2, n // 2 + 1)}
    cases.update((a * r, r) for a in (2, 4) for r in (16, 24, 32, 48, 64))
    cases.update({(1024, 9), (1280, 12), (4096, 3), (4096, 2)})
    prefixes = sum(check(*item) for item in sorted(cases))
    print(len(cases), "instances and", prefixes, "nonempty prefixes")
    print("separated ordered pairs and tight cases:", all_gaps())
