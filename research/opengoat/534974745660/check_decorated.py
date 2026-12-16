"""Exhaust the legal simplifications, truth tables and signed maps of one block."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product


FREE = tuple(range(2, 8))
TRIPLES = ((1, 4, 5), (1, 6, 7), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 5, 6))
F = frozenset([frozenset((1, 2, 4))] +
              [frozenset(s * v for v in edge) for s in (-1, 1) for edge in TRIPLES])


def restrict(formula, bit):
    return frozenset(c - {-bit} for c in formula if bit not in c)


def moves(formula):
    literals = set().union(*formula)
    units = {next(iter(c)) for c in formula if len(c) == 1}
    pure = {x for x in literals if -x not in literals}
    for v in units | pure:
        yield ("assign", v), restrict(formula, v)
    for c in formula:
        if any(other < c for other in formula):
            yield ("subsume", c), formula - {c}


@lru_cache(maxsize=None)
def terminal(formula):
    steps = list(moves(formula))
    if not steps:
        return {formula}
    return set().union(*(terminal(after) for _, after in steps))


def models(formula):
    out = set()
    for word in product((0, 1), repeat=6):
        signed = {v if b else -v for v, b in zip(FREE, word)}
        if all(c & signed for c in formula):
            out.add(word)
    return out


def automorphisms(formulas):
    # Test every signed bijection on 2,...,7 from either branch to either target.
    result = [[[], []], [[], []]]
    for image in permutations(FREE):
        for signs in product((-1, 1), repeat=6):
            pos = tuple(v * s for v, s in zip(image, signs))
            table = dict(zip(FREE, pos))
            table.update({-x: -y for x, y in zip(FREE, pos)})
            for source, f in enumerate(formulas):
                renamed = frozenset(frozenset(table[v] for v in c) for c in f)
                for target, g in enumerate(formulas):
                    if renamed == g:
                        result[source][target].append(pos)
    return result


def main():
    residuals = []
    for t in (0, 1):
        reduced = restrict(F, 1 if t else -1)
        steps = [tag for tag, _ in moves(reduced)]
        assert steps == ([] if t else [("subsume", frozenset((2, 4, 6)))])
        stop, = terminal(reduced)
        assert not list(moves(stop))
        assert set().union(*stop) == {s * i for s in (-1, 1) for i in FREE}
        assert Counter(map(len, stop)) == {2: 3 - t, 3: 7 + t}
        before = models(reduced)
        assert before == models(stop)
        assert before == {(t, t, *bits) for bits in product((0, 1), repeat=4)
                          if bits.count(t) <= 1 and (t or bits[0])}
        print("port 1", t, "widths", dict(Counter(map(len, stop))))
        print("words on 2,...,7", ["".join(map(str, w)) for w in sorted(before)])
        print("signed counts", [(j, sum(j in c for c in stop),
                                 sum(-j in c for c in stop)) for j in FREE])
        residuals.append(stop)
    maps = automorphisms(residuals)
    print("map counts", [[len(cell) for cell in row] for row in maps])
    assert not maps[0][1] and not maps[1][0]
    for i in range(2):
        print(f"automorphisms of branch {i}", maps[i][i])
        assert all(min(image) > 0 for image in maps[i][i])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    main()
