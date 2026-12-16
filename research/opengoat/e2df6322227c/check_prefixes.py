"""Check every partial selector assignment for the ordered cache rule.

The enumeration is finite. It also checks all subsets of the selectors,
although the specified tie rule actually processes them in index order.
"""
from array import array
from collections import Counter
from itertools import combinations, product


def instance(n):
    def v(i, j):
        return 7*(i % n) + j

    def y(j):
        return 7*n + 1 + j % (16*n)

    clauses = []

    def pair(*triple):
        clauses.append(triple)
        clauses.append(tuple(-t for t in triple))

    for i in range(n):
        for a, b, c in combinations(range(1, 8), 3):
            if a ^ b ^ c == 0 and (a, b, c) != (1, 2, 3):
                pair(v(i, a), v(i, b), v(i, c))
        pair(v(i, 1), v(i, 2), v(i+1, 1))
    for j in range(16*n):
        pair(y(j), y(j+2), y(j+5))
        clauses.append((y(j), y(j+3), y(j+6)))
    pair(v(0, 4), y(0), y(3))
    for i in range(n):
        for j in range(16*i, 16*i+16, 2):
            pair(23*n+1+i, y(j), y(j+1))
    assert len(clauses) == 78*n + 2
    return clauses


def audit_core():
    # A true triple constraint requires both binary colours.
    lines = [t for t in combinations(range(1, 8), 3) if t[0] ^ t[1] ^ t[2] == 0]
    assert len(lines) == 7
    seen = Counter()
    for x in product((0, 1), repeat=7):
        mono = [t for t in lines if len({x[i-1] for i in t}) == 1]
        assert mono
        if mono == [(1, 2, 3)]:
            seen[x[:3]] += 1
    assert set(seen) == {(0, 0, 0), (1, 1, 1)}
    print("exposed triples and extension counts", dict(seen))


def key_and_priority(clauses, word):
    n = len(word)
    true = {(23*n+i+1) * (2*b-1) for i, b in enumerate(word) if b != -1}
    false = {-t for t in true}
    left = [tuple(t for t in c if t not in false) for c in clauses if true.isdisjoint(c)]
    k = len(true)
    assert len(left) == 78*n+2-8*k
    support = {frozenset(c) for c in left}
    assert len(support) == len(left)
    assert all(2 <= len(c) <= 3 and len(set(map(abs, c))) == len(c) for c in left)
    assert all(frozenset(p) not in support
               for c in left if len(c) == 3 for p in combinations(c, 2))
    names = {}
    code = array("h")
    occurrences = Counter()
    paired = Counter()
    parent = list(range(24*n + 1))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for c in left:
        # Count each complementary triple pair once on its positive member.
        if len(c) == 3 and all(t > 0 for t in c) and frozenset(-t for t in c) in support:
            paired.update(c)
        for t in c:
            u = abs(t)
            occurrences[t] += 1
            if u not in names:
                names[u] = (len(names)+1) * (1 if t > 0 else -1)
            code.append(names[u] if t > 0 else -names[u])
            parent[root(u)] = root(abs(c[0]))
        code.append(0)
    assert len(names) == 24*n - k and len({root(i) for i in names}) == 1
    assert all(v > 0 for v in names.values())
    # No restriction of either constant assignment can satisfy every
    # touched clause when each variable meets a complementary pair.
    for u in names:
        assert paired[u] and occurrences[u] and occurrences[-u]
        delta = occurrences[u] - occurrences[-u]
        if 7*n < u <= 23*n:
            assert 2 <= delta <= 4 and paired[u] <= 5
        elif u <= 7*n:
            assert delta == 0 and paired[u] <= 4
        else:
            assert delta == 0 and paired[u] == 8
    if k < n:
        choice = max(names, key=lambda u: (paired[u], occurrences[u]+occurrences[-u],
                                            -abs(names[u])))
        assert choice == 23*n+1+word.index(-1)
    return code.tobytes()


def audit(n):
    clauses = instance(n)
    keys = set()
    prefixes = 0
    for word in product((-1, 0, 1), repeat=n):
        code = key_and_priority(clauses, word)
        assert code not in keys
        keys.add(code)
        # A true prefix has a possibly empty tail of unassigned selectors.
        if -1 not in word or all(b == -1 for b in word[word.index(-1):]):
            prefixes += 1
    assert prefixes == 2**(n+1)-1
    assert len(keys) == 3**n
    print(f"n={n} partial keys={len(keys)} prefix keys={prefixes}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    audit_core()
    for size in (5, 7):
        audit(size)
