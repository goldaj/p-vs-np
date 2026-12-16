"""Look for a counterexample to the sign invariant on small stacks and streams."""
from itertools import product


def step(stack, sign):
    if stack and stack[0] != sign:
        return stack[1:]
    return (sign,) + stack


def value(sign):
    return 1 if sign else -1


def main():
    starts = [()] + [(b,) * n for n in range(1, 7) for b in (False, True)]
    streams = transitions = 0
    for s in starts:
        for length in range(13):
            for word in product((False, True), repeat=length):
                stack = s
                balance = sum(map(value, s))
                streams += 1
                for sign in word:
                    stack = step(stack, sign)
                    balance += value(sign)
                    transitions += 1
                    assert len(set(stack)) <= 1, (s, word, stack)
                    assert stack == (balance > 0,) * abs(balance), (s, word, stack)
    # Dropping the initial uniformity hypothesis would fail even with a nonempty stream.
    assert step((False, True), False) == (False, False, True)
    print("stack/stream pairs", streams, "prefix transitions", transitions)


if __name__ == "__main__":
    main()
