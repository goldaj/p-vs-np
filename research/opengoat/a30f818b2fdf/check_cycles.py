"""Count paired-slot placements exactly and test the loose-cycle bounds."""
from collections import Counter
from itertools import permutations
from math import comb, perm, prod


def placements(B, k, r):
    # Ordered slots for the 2k fixed endpoints followed by r spare stubs.
    return perm(B // 3, k) * 6**k * perm(k, r)


def full_permutations():
    # Three labelled pairs go first, then three labelled potential spares.
    counts = Counter()
    for slots in permutations(range(9)):
        for k in range(1, 4):
            i = 2 * k - 2
            if slots[i] // 3 != slots[i+1] // 3:
                break
            triples = {s // 3 for s in slots[:2*k]}
            assert len(triples) == k
            for r in range(k + 1):
                if r and slots[2*k+r-1] // 3 not in triples:
                    break
                counts[k, r] += 1
    for (k, r), c in counts.items():
        assert c == placements(9, k, r) * perm(9-2*k-r, 9-2*k-r)
    assert len(counts) == 9
    print("labelled permutations", perm(9, 9), "pair and spare cases", len(counts))


def worst_choices(k, r):
    # Maximize the number of ordered incident choices over all degree lists
    # (2+r_1,...,2+r_k) with sum r_i = r. No sign constraints needed.
    if (k, r) not in memo:
        memo[k, r] = max((x+1)*(x+2)*worst_choices(k-1, r-x) for x in range(r+1))
    return memo[k, r]


memo = {(0, r): int(r == 0) for r in range(65)}


def grid():
    count = 0
    for n in range(3, 33):
        for M in range(4*n, 5*n+1):
            B = 3*M
            for k in range(3, n+1):
                for r in range(k+1):
                    choices = perm(n, k) * worst_choices(k, r)
                    assert worst_choices(k, r) == 2**k * 3**r
                    a = choices * placements(B, k, r)
                    b = perm(B, 2*k+r)
                    assert 5**k * a <= 2**k * b
                    count += 1
    print("exact union estimates", count)


def repeated():
    checks = 0
    for M in range(4, 401):
        # For j+1 <= M/2 the exact adjacency ratio is at most 3/4.
        for j in range(M // 2):
            assert 4*6*(M-j)*(2*j+1) <= 3*(3*M-2*j)*(3*M-2*j-1)
            checks += 1
        assert comb(3*M, M) * (3*M+1) * 4**M >= 27**M
    print("paired-only ratios", checks, "binomial lower bounds", 397)


def fair_steps():
    # Setting z_0 to either bit lets pure literals erase the remaining cycle.
    # A literal is (variable, satisfying bit). Outside variables are never set.
    total = 0
    for k in range(3, 11):
        for mask in range(1 << k):
            bits = [(mask >> j) & 1 for j in range(k)]
            clauses = [[(j, bits[j]), ((j+1) % k, 1-bits[(j+1) % k]), (k+j, 1)]
                       for j in range(k)]
            for direction in (1, -1):
                F = clauses
                for step in range(k):
                    v = (step * direction) % k
                    value = bits[v] if direction == 1 else 1-bits[v]
                    if step:
                        assert {b for c in F for u, b in c if u == v} == {value}
                    F = [[(u, b) for u, b in c if u != v] for c in F
                         if (v, value) not in c]
                    assert all(len(c) >= 2 for c in F)
                assert not F
                total += 1
    print("private deletion histories", total)


if __name__ == "__main__":
    full_permutations()
    grid()
    repeated()
    fair_steps()
