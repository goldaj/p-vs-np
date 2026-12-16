"""Direct circuits, minimal even-row constraints, and small hitting numbers.

Run with plain Python 3 and assertions enabled. Integers encode sets.
The bit at position x in a truth table is its value at input x.
"""
from functools import lru_cache
from itertools import combinations
from math import comb


def masks(n, k):
    for indices in combinations(range(n), k):
        yield sum(1 << i for i in indices)


def all_functions(n):
    """Enumerate sets of available wire functions, permitting arbitrary sharing."""
    rows = range(1 << n)
    ones = (1 << len(rows)) - 1
    inputs = {sum(1 << x for x in rows if x >> i & 1) for i in range(n)}
    initial = frozenset(inputs | {0})  # An absent wire reads false.
    states, seen = {initial}, set(initial)
    for k in range(n-3):
        more = set()
        for state in states:
            # Empty AND and NOT of an absent wire both give ones.
            # Empty OR gives zero. Repetition and unary AND/OR add no value.
            possible = {ones ^ a for a in state}
            for a, b in combinations(state, 2):
                possible.add(a & b)
                possible.add(a | b)
            seen.update(possible)
            if k+1 < n-3:
                for value in possible-state:
                    more.add(state | {value})
        states = more
    return seen - {0}


def constraints(n, even):
    for free in masks(n, 3):
        fixed = ((1 << n) - 1) ^ free
        cells = {}
        for x in even:
            k = x & fixed
            cells[k] = cells.get(k, 0) | (1 << x)
        assert len(cells) == 1 << (n-3)
        assert all(m.bit_count() == 4 for m in cells.values())
        yield from cells.values()
    for pair in masks(n, 2):
        yield sum(1 << x for x in even if (x | pair) == (1 << n)-1)


def minimal(family):
    out = []
    for a in sorted(set(family), key=lambda x: (x.bit_count(), x)):
        if not any(a & h == h for h in out):
            out.append(a)
    return set(out)


def bits(mask):
    while mask:
        p = mask & -mask
        mask ^= p
        yield p


def solve(family, budget):
    """Exact hitting via an unhit constraint and disjoint branch cases."""
    @lru_cache(maxsize=10000)
    def visit(todo, left):
        if not todo:
            return 0
        if not todo[0] or left == 0:
            return None
        # Any pairwise disjoint subfamily needs at least this many rows.
        used, packing = 0, 0
        freq = {}
        for c in todo:
            if not (c & used):
                packing += 1
                if packing > left:
                    return None
                used |= c
            for b in bits(c):
                freq[b] = 1+freq.get(b, 0)
        if max(freq.values()) * left < len(todo):
            return None
        # Pick an uncovered condition of smallest size.
        ban = 0
        for b in sorted(bits(todo[0]), key=freq.get, reverse=True):
            reduced = {c & ~ban for c in todo if c & b == 0}
            if 0 not in reduced:
                nxt = tuple(sorted(reduced, key=lambda x: (x.bit_count(), x)))
                sub = visit(nxt, left-1)
                if sub is not None:
                    return sub | b
            ban |= b
        return None

    return visit(tuple(sorted(family, key=lambda x: (x.bit_count(), x))), budget)


def shifted(n):
    w = (2, 1, 3, 2, 0, 0, 1, 0)[n % 8]
    r = (n - n%2 - w) % 4
    return w, r


def translated_mask(n):
    w, r = shifted(n)
    t = (1 << w)-1
    h = sum(1 << x for x in range(1 << n) if (x ^ t).bit_count() % 4 == r)
    if n % 2:
        for i in range(1, w):
            h |= 1 << (((1 << n)-1) ^ (1 << i))
    return h


def shifted_count(n):
    return 2**(n-2) - 2**(n//2-1) + int(n % 8 == 3)


def check_translations():
    for n in range(4, 12):
        h = translated_mask(n)
        even = [x for x in range(1 << n) if x.bit_count() % 2 == 0]
        assert h.bit_count() == shifted_count(n)
        assert not h & ~sum(1 << x for x in even)
        assert all(h & a for a in constraints(n, even))


def audit(n):
    even = [x for x in range(1 << n) if x.bit_count() % 2 == 0]
    emask = sum(1 << x for x in even)
    family = minimal(constraints(n, even))
    fs = all_functions(n)
    assert minimal(f & emask for f in fs) == family
    residue = (2 * (n // 2)) % 4
    h = sum(1 << x for x in even if x.bit_count() % 4 == residue)
    assert all(f & h for f in fs)
    t = translated_mask(n)
    assert all(f & t for f in fs)
    lower = len(even) - len(even)*(n + 2*(n*n//4))//(n*n)
    for k in range(lower, h.bit_count()+1):
        m = solve(family, k)
        if m is not None:
            assert m.bit_count() == k and m & emask == m
            assert all(f & m for f in fs)
            assert t.bit_count() == k
            print(n, len(fs), len(family), h.bit_count(), t.bit_count(), k,
                  [x for x in even if m >> x & 1], flush=True)
            return
    raise AssertionError("Construction missing")


def check_counts():
    for n in range(4, 201):
        totals = [sum(comb(n,k) for k in range(r, n+1, 4)) for r in range(4)]
        w, r = shifted(n)
        extra = max(0, w-1) if n % 2 else 0
        assert totals[r] == min(totals)
        assert totals[r] + extra == shifted_count(n)
        u, v = totals[0]-totals[2], totals[1]-totals[3]
        assert u*u+v*v == 2**n
        assert totals[0]+totals[2] == 2**(n-1)
        if n % 2 == 0:
            assert min(totals[0], totals[2]) <= 2**(n-2)
        else:
            assert abs(totals[(n-1)%4]-2**(n-2)) == 2**((n-3)//2)


if __name__ == "__main__":
    check_counts()
    check_translations()
    print("n nonzero_functions minimal_constraints top_residue_size translated_size minimum selected_even_rows")
    for n in (4, 5, 6):
        audit(n)
