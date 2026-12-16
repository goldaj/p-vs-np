"""Check the cyclic-band certificate against literal retained scans.

Only the Python standard library is needed. Vertices are ordinary (row, column)
pairs. Each occurrence of an edge has a separate (scan, position) label.
"""
from collections import Counter, defaultdict


def sample(n, r, full=False):
    assert r >= 4 and n >= 4 * r
    width = 2 * r - 4
    vertices = {(i, (i + d) % n) for i in range(n) for d in range(r)}
    row = sorted(vertices)
    column = sorted(vertices, key=lambda v: (v[1], v[0]))
    assert len(vertices) == n * r
    assert row[0] == column[0] == (0, 0)
    assert row[-1] == column[-1] == (n - 1, n - 1)

    def L(j):
        return 0, j

    def B(x):
        return n - x, n - 1

    def T(x, y):
        return n - x, y

    E, F = (n - 2, n - 2), (1, 1)
    lip = {L(j) for j in range(r)} | {B(x) for x in range(1, r + 1)} | {E, F}
    triangle = {T(x, y) for x in range(1, r) for y in range(r - x)}
    seam = lip | triangle
    core = lip | {T(x, y) for x in range(1, r) for y in range(r - x)
                  if x <= 2 or y <= 1}
    interior = vertices - seam
    assert len(seam) == 2 * r + 2 + r * (r - 1) // 2 and len(core) == 6 * r - 8
    assert interior == {v for v in vertices if v[0] <= v[1] and
                        1 <= v[0] <= n - 3 and 2 <= v[1] <= n - 2}

    # Some seam vertices are incident to both banks. Keep the two tags.
    start = {L(j) for j in range(2, r)} | {F} | {T(x, r - 1 - x) for x in range(1, r - 2)}
    end = {B(x) for x in range(3, r + 1)} | {E} | {T(x, r - 1 - x) for x in range(3, r)}
    assert len(start) == len(end) == width
    adj = defaultdict(list)
    inner_edges = defaultdict(list)
    starts, ends = {}, {}
    indeg, outdeg = Counter(), Counter()
    for tag, scan in enumerate([row, column]):
        for pos, (u, v) in enumerate(zip(scan, scan[1:])):
            edge = (tag, pos)
            adj[u].append(v)
            adj[v].append(u)
            if u in seam and v in seam:
                inner_edges[frozenset((u, v))].append(edge)
                continue
            if u in interior and v in interior:
                a, b = sorted((u, v), key=sum)
                assert sum(a) < sum(b)
                assert b[0] - a[0] <= r - 2
            else:
                s, z = (u, v) if u in seam else (v, u)
                if z[0] <= r - 2:
                    assert s in start and s not in starts
                    starts[s] = z
                    a, b = s, z
                else:
                    assert z[0] >= n - r and s in end and s not in ends
                    ends[s] = z
                    a, b = z, s
            outdeg[a] += 1
            indeg[b] += 1
    assert starts.keys() == start and ends.keys() == end
    assert all(indeg[v] == outdeg[v] == 2 for v in interior)
    assert all(len(adj[v]) == (2 if v in [L(0), B(1)] else 4) for v in vertices)
    assert all(2 * sum(w not in core for w in adj[v]) <= len(adj[v]) - 2 for v in core)

    # Paths from start to end through the seam, opposite to the directed
    # interior. Paths can share vertices. Distinct uses must have distinct tags.
    paths = []
    for j in range(2, r):
        p = [L(j)]
        for x in range(1, j):
            p += [T(x, j - x), T(x, j - x - 1)]
        p += [B(j)]
        if j == 2:
            p += [B(x) for x in range(3, r + 1)] + [T(r - 1, 0)]
        paths.append(p)
    paths.append([T(1, r - 2), B(1), B(2), E, B(r)])
    if r == 4:
        paths.append([F, T(2, 1), E])
    else:
        paths.extend([[F, T(r - 2, 1)], [T(2, r - 3), E]])
    paths.extend([[T(x, r - 1 - x)] for x in range(3, r - 2)])
    assert Counter(p[0] for p in paths) == Counter(start)
    assert Counter(p[-1] for p in paths) == Counter(end)

    def check_paths(walks):
        used = set()
        for p in walks:
            for a, b in zip(p, p[1:]):
                tags = inner_edges[frozenset((a, b))]
                e = next((e for e in tags if e not in used), None)
                assert e is not None, (a, b)
                used.add(e)
        return used

    routed = check_paths(paths)
    # Equality forces unused edges to be monochromatic and each path monotone.
    # Check that just these implications force the whole seam to have one colour.
    known = {L(0)}
    while True:
        before = len(known)
        for endpoints, tags in inner_edges.items():
            if known.intersection(endpoints) and any(e not in routed for e in tags):
                known.update(endpoints)
        for p in paths:
            for i, a in enumerate(p):
                if a in known:
                    last = max(j for j, b in enumerate(p) if b in known)
                    known.update(p[i:last + 1])
                    break
        if len(known) == before:
            break
    assert known == seam

    # A separate packing extends the two ports at each noncore boundary cell.
    extensions = []
    for x in range(3, r - 2):
        y = r - 1 - x
        extensions.append([T(i, y) for i in range(x, 1, -1)])
        extensions.append([T(x, j) for j in range(y, 0, -1)])
    assert Counter(p[0] for p in extensions) == Counter(start - core) + Counter(end - core)
    assert all(p[-1] in core for p in extensions)
    check_paths(extensions)

    # Construct the schedule directly. Check every prefix, including all joins.
    def signed(v):
        return tuple(j - n if j >= n - r else j for j in v)

    order = sorted(interior, key=lambda u: (sum(u), u)) + sorted(seam, key=signed)
    assert len(order) == len(set(order)) == n * r
    done = set()
    cut = peak = 0
    for p, v in enumerate(order, 1):
        diff = len(adj[v]) - 2 * sum(w in done for w in adj[v])
        if p > len(interior):
            assert diff <= 0 or (v == B(r) and diff == 2 and p == len(interior) + 1)
        cut += diff
        done.add(v)
        if p <= len(interior):
            assert cut <= 2 * width
        if p == len(interior):
            assert cut == 2 * width
        peak = max(peak, cut)
    assert cut == 0 and peak == 4 * r - 6

    if full:
        # Count prefix cuts another way. Edge (u,v) crosses exactly the prefixes
        # between the earlier and later endpoint in the proposed order.
        rank = {v: i for i, v in enumerate(order)}
        changes = [0] * len(order)
        for scan in (row, column[::-1]):
            for u, v in zip(scan, scan[1:]):
                a, b = sorted((rank[u], rank[v]))
                changes[a] += 1
                changes[b] -= 1
        values = []
        current = 0
        for increment in changes:
            current += increment
            values.append(current)
        assert current == 0 and max(values) == peak
        print(f"n={n} r={r} peak={peak} first peak at size {1 + values.index(peak)}")
        print("Half-size prefix cut:", values[len(values) // 2 - 1])
        print("Interior size, seam size, core size:", len(interior), len(seam), len(core))
        print("Seam paths, distinct routed edges:", len(paths), len(routed))
    return n * r


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    instances = {(n, r) for r in range(4, 33) for n in (4*r, 4*r+1, 7*r)}
    instances.update((128 * (r - 2), r) for r in range(4, 19))
    instances.update([(1024, 9), (1025, 9)])
    total = sum(sample(n, r, (n, r) == (1024, 9)) for n, r in sorted(instances))
    print("Instances:", len(instances), "Nonempty prefixes:", total)
