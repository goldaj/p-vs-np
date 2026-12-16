"""Independent common-scan obstruction search on the given 15 systems."""
from collections import Counter
from itertools import combinations, product
from functools import reduce
from operator import and_


AB = "0,01235,126,134,234,356,456".split(",")
AC = "0123,0145,2345,0246,1346,1256,0356".split(",")
BC = "0123,0245,1345,1246,0346,0156,2356".split(",")
CODES = (
    "01040662 01043660 01043662 01044660 02040661 "
    "02043660 02044660 02044661 04053662 01062460 "
    "01064660 02062460 02063660 03062460 04054661"
).split()
VERTICES = range(21)
FULL = (1 << 21) - 1


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def triples(code):
    extra = {code[j:j + 2] for j in range(0, 8, 2)}
    assert len(extra) == 4
    for i, j, k in product(range(7), repeat=3):
        if str(j) in AB[i] or f"{i}{j}" in extra:
            continue
        if str(k) not in AC[i] and str(k) not in BC[j]:
            yield (1 << i) | (1 << (7 + j)) | (1 << (14 + k))


SYSTEMS = [list(triples(code)) for code in CODES]
UNION = sorted(set().union(*SYSTEMS))


def name(edge):
    i, j, k = bits(edge)
    return f"{i}{j - 7}{k - 14}"


def membership(v):
    """Bit S of the result is 1 iff the vertex v lies in subset S."""
    step = 1 << v
    word = ((1 << step) - 1) << step
    period = 2 * step
    while period < (1 << 21):
        word |= word << period
        period *= 2
    return word


def stalls():
    present = [membership(v) for v in VERTICES]
    inside = {e: reduce(and_, (present[v] for v in bits(e))) for e in UNION}
    all_subsets = (1 << (1 << 21)) - 1
    stalled = all_subsets ^ 1  # exclude the empty subset
    for v in VERTICES:
        pairs = set()
        for code in SYSTEMS:
            incident = [e for e in code if e & (1 << v)]
            pairs.update(combinations(incident, 2))
        protected = 0
        for e, f in pairs:
            protected |= inside[e] & inside[f]
        stalled &= (all_subsets ^ present[v]) | protected
    # Bit S belongs to strict iff S properly contains a nonempty stall.
    strict = 0
    for v in VERTICES:
        strict |= ((stalled | strict) << (1 << v)) & present[v]
    return list(bits(stalled)), list(bits(stalled & ~strict))


CERTS = {
    # Default code, followed by exceptional vertices (one-based codes).
    0x03F378: (10, {}),
    0x08EC9D: (1, {0: 13, 11: 13}),
    0x1C66B5: (2, {}),
    0x1E99ED: (13, {6: 1}),
}


def witnesses(mask):
    base, override = CERTS[mask]
    for v in bits(mask):
        d = override.get(v, base)
        edges = [e for e in SYSTEMS[d - 1] if e & mask == e and e & (1 << v)]
        assert len(edges) >= 2 and edges[0] != edges[1]
        yield v, d, name(edges[0]), name(edges[1])


def core(mask, systems=SYSTEMS):
    """Peel in vertex order, testing degrees separately in every system."""
    order = []
    while mask:
        for v in bits(mask):
            if all(sum(1 for e in code if e & mask == e and e & (1 << v)) <= 1
                   for code in systems):
                mask ^= 1 << v
                order.append(v)
                break
        else:
            break
    return mask, order


def by_deletions():
    """Branch at every vertex of a core, then peel again and merge equal cores."""
    todo = [core(FULL)[0]]
    seen, leaves = set(), set()
    while todo:
        mask = todo.pop()
        if not mask or mask in seen:
            continue
        seen.add(mask)
        children = {core(mask ^ (1 << v))[0] for v in bits(mask)} - {0}
        if not children:
            leaves.add(mask)
        todo.extend(children - seen)
    return sorted(seen), sorted(leaves)


def check():
    assert len(SYSTEMS) == len(set(CODES)) == 15
    assert len(UNION) == 22 and all(len(set(c)) == len(c) == 18 for c in SYSTEMS)
    a, b = stalls()
    assert (a, b) == by_deletions()
    assert (len(a), len(b)) == (99, 28)
    assert all(any(m & s == m for m in b) for s in a)
    assert b == [s for s in a if not any(t != s and t & s == t for t in a)]
    print("Nonempty stalls by size:", dict(sorted(Counter(map(int.bit_count, a)).items())))
    print("Minimal stalls:", " ".join(f"{m:06x}" for m in b))
    for mask in CERTS:
        assert mask in b
        print(f"{mask:06x}", " ".join(
            f"{v}@{d}:{e},{f}" for v, d, e, f in witnesses(mask)))
    assert not reduce(and_, CERTS)
    assert all(any(s & (1 << h) == 0 for s in CERTS) for h in VERTICES)
    assert all(s & 9 for s in CERTS)
    # Minimum number of distinct obstructions needed to rule out all singletons.
    counts = [sum(not reduce(and_, z) for z in combinations(b, k)) for k in range(1, 5)]
    assert counts == [0, 0, 0, 43]
    print("Empty intersections at k = 1..4:", counts)
    # Also check every pair, with and without the relaxation to the union.
    winners = []
    for i, j in combinations(VERTICES, 2):
        deleted = (1 << i) | (1 << j)
        succeeds = all(deleted & m for m in b)
        assert succeeds == (core(FULL ^ deleted)[0] == 0)
        assert succeeds == (core(FULL ^ deleted, [UNION])[0] == 0)
        if succeeds:
            winners.append((i, j))
    assert len(winners) == 26 and (0, 3) in winners
    print("Winning pairs:", winners)
    rem, order = core(FULL ^ 9, [UNION])
    assert not rem and len(order) == 19
    print("Union scan after deleting A0 and A3:", order)
    bad = [(v, name(e), name(f)) for v in VERTICES for e, f in combinations(UNION, 2)
           if e & f & (1 << v) and not any(e in c and f in c for c in SYSTEMS)]
    assert bad == [(0, "064", "045")]
    print("Incident pairs not in a common code:", bad)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    check()
