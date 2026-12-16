"""Try to refute the pair/triple test over all residues modulo nine.

Enumerate the possible residues for a table with NO pair or triple witness.
The degree equations are necessary modulo nine even when E takes integer
values. Process sets by size and verify that each step has a single extension.
"""
from itertools import combinations


def check(n):
    rows = {}
    tested = 0
    for size in range(n + 1):
        for members in combinations(range(n), size):
            mask = sum(1 << i for i in members)
            if size < 4:
                rows[mask] = 0  # empty and singletons vanish, no small witness
                continue
            proper = sum((-1) ** sub.bit_count() * value
                         for sub, value in rows.items() if sub & mask == sub)
            allowed = [r for r in range(9) if (proper + (-1) ** size * r) % 9 == 0]
            assert allowed == [0], (n, members, allowed)
            rows[mask] = allowed[0]
            tested += len(range(9))
    assert len(rows) == 1 << n and not any(rows.values())
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    print(sum(check(n) for n in range(10)), "residue trials for dimensions 0 through 9")
