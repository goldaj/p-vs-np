"""Look for exceptions to the breakpoint identity in the exact task domain."""
from itertools import product


def bp(seq):
    return sum(y != x + 1 for x, y in zip(seq, seq[1:]))


def check():
    alphabet = range(4)
    words = [w for k in range(4) for w in product(alphabet, repeat=k)]
    counts = [0, 0]
    for a, b, x, y in product(words, words, alphabet, alphabet):
        left = a + (x,)
        right = (y,) + b
        expected = 0 if x + 1 == y else 1
        found = bp(left + right) - bp(left) - bp(right)
        assert found == expected, (left, right, found)
        counts[found] += 1
    assert counts == [3 * 85**2, 13 * 85**2]
    print("No new breakpoint:", counts[0])
    print("One new breakpoint:", counts[1])
    print("Total:", sum(counts))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    check()
