"""An example showing why the clean side of the criterion is unbounded."""
from collections import Counter
from itertools import product

COLOURS = range(3)
LETTERS = tuple(product((None, *COLOURS), (False, True)))
START = (1, 1, 1, 0, 0, 0, 0, 0, 0)


def step(v, colour, neutral):
    # This map is linear for each fixed input letter. Both phases use it.
    mask = [int(neutral or colour == i) for i in COLOURS]
    return (tuple(mask[i] * v[i] for i in COLOURS)
            + tuple(mask[i] * (v[i] + v[i+3]) for i in COLOURS)
            + (0, 0, 0))


def main():
    # Keep one multiplicity per joint state of the reader and the language check.
    frontier = Counter({(START, 0, 0, frozenset(COLOURS)): 1})
    cases = 0
    totals = []
    failures = set()
    for n in range(66):
        totals.append(sum(frontier.values()))
        nxt = Counter()
        for (v, absent, keeps, clean), count in frontier.items():
            for i in COLOURS:
                assert bool(v[i]) == (i in clean)
                assert v[3+i] == n * v[i]
                for delay in (30, 31, 64, 65):
                    f = delay * v[i] - v[i+3]
                    if i not in clean:
                        assert f == 0
                    elif not f:
                        failures.add((delay, n))
                    cases += 1
            for c, neutral in LETTERS:
                missing = absent + int(c is None)
                marked = keeps + int(not neutral)
                if missing > 1 or (n + 1 > 3 and marked > 2):
                    continue
                new = clean if neutral else clean.intersection([c])
                nxt[step(v, c, neutral), missing, marked, new] += count
        frontier = nxt
    assert failures == {(t, t) for t in (30, 31, 64, 65)}
    assert totals[0] == 1
    for n in range(1, len(totals)):
        # At most one None. The flag constraint is independent of this choice.
        flags = 2 ** n if n <= 3 else 1 + n + n * (n - 1) // 2
        assert totals[n] == (3 ** n + n * 3 ** (n - 1)) * flags
    print(cases, "state/colour/delay checks through length 65")
    print("first clean failures (delay, length)", sorted(failures))


if __name__ == "__main__":
    main()
