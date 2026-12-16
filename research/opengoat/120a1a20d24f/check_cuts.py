"""Audit the sample lengths and the parity-preserving splice.

All enumerations here are finite. The Lean proof establishes the prefix cap
from minimality and dimension instead of assuming it.
"""
from itertools import product


def count(p):
    return 8 if p <= 1 else 7 if p <= 13 else 6 if p <= 15 else 5


def schedule():
    cases = 0
    missing = []
    for p, q in product(range(41), range(65)):
        if p + 1 + q < 26:
            continue
        for j in range(count(p)):
            for i in range(j):
                cut = min(2*i, q)
                new = p + 1 + cut + max(q - 2*j, 0)
                old = p + 1 + q
                good = cut % 2 == 0 and old - new == 2*(j - i)
                if p <= 17:
                    assert 2*j <= q and good
                    cases += 1
                elif not good:
                    missing.append((p, q, i, j))
    print("sample pairs under the cap", cases)
    print("first incomplete schedule if the cap is omitted", min(missing))
    assert min(missing) == (18, 7, 0, 4)
    return cases


def prefix():
    cuts = 0
    for p in range(18, 201):
        # The proof needs only the first ten even positions.
        for j in range(10):
            for i in range(j):
                a, b = 2*i, 2*j
                assert a < b <= p and a % 2 == b % 2
                word = list(range(p)) + ["marked", "tail"]
                splice = word[:a] + word[b:]
                assert "marked" in splice
                assert len(word) - len(splice) == 2*(j-i)
                cuts += 1
    print("prefix pairs checked", cuts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    schedule()
    prefix()
