"""Finite checks for incidence cycle moments and the adaptive path invariant."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import perm
from random import Random


def moment(n, m, length, signed):
    r = 3 if signed else 6
    return Fraction(perm(n, length) * perm(m, length) * r**length,
                    2 * length * (n * (n - 1))**length)


def enumerate_three():
    # Order the clause nodes 0,1,2. For three clause nodes this selects
    # precisely one of the 6 rotations and reversals of every simple cycle.
    triples = [tuple(i * s for i, s in zip(v, signs))
               for v in combinations(range(1, 5), 3)
               for signs in product([-1, 1], repeat=3)]
    total = raw = opposite = 0
    for rows in product(triples, repeat=3):
        total += 1
        pairs = []
        for j in range(3):
            common = set(map(abs, rows[j-1])).intersection(map(abs, rows[j]))
            pairs.append([(x, (x in rows[j-1]) != (x in rows[j])) for x in common])
        for pick in product(*pairs):
            if len({x for x, _ in pick}) == 3:
                raw += 1
                opposite += all(matches for _, matches in pick)
    assert total == 32768
    assert Fraction(raw, total) == moment(4, 3, 3, False)
    assert Fraction(opposite, total) == moment(4, 3, 3, True)
    return total, raw, opposite


def dfs(n, data):
    # A row for (i,j), i < j, holds their two signs and the attachment t.
    unseen = set(range(n))
    stack, done, tested = [], set(), set()
    hits = backtracks = best = 0
    while unseen or stack:
        if not stack:
            i = min(unseen)
            unseen.remove(i)
            stack.append((i, 1, None))
        used = {u for _, _, u in stack[1:]}
        assert len(used) == len(stack) - 1
        for (i, a, _), (j, b, t) in zip(stack, stack[1:]):
            k, l = sorted((i, j))
            signs = (a, -b) if i < j else (-b, a)
            assert (*signs, t) in data[k, l]
        best = max(best, len(stack))
        i, need, _ = stack[-1]
        for j in sorted(unseen):
            pair = tuple(sorted((i, j)))
            if pair in tested:
                continue
            tested.add(pair)
            for x, y, colour in data[pair]:
                src, dst = (x, y) if i < j else (y, x)
                if src == need and colour not in used:
                    stack.append((j, -dst, colour))
                    unseen.remove(j)
                    hits += 1
                    break
            else:
                continue
            break
        else:
            assert all(tuple(sorted((i, j))) in tested for j in unseen)
            done.add(i)
            stack.pop()
            backtracks += 1
        assert hits <= len(done) + len(stack)
        assert len(tested) >= len(done) * len(unseen)
        assert len(done) + len(stack) + len(unseen) == n
    assert backtracks == n
    return best


def main():
    print("formula, incidence, opposite counts:", *enumerate_three())
    count = 0
    for n in range(3, 65):
        for length in range(3, n+1):
            for signed in (False, True):
                base = 15 if signed else 30
                assert moment(n, 5*n, length, signed) <= Fraction(n * base**length,
                                                                  (n-1)*2*length)
                count += 1
    print(count, "exact first moment inequalities")
    rng = Random(2370)
    lengths = []
    for n in range(3, 20):
        for _ in range(100):
            data = {pair: [(rng.choice((-1, 1)), rng.choice((-1, 1)), rng.randrange(2*n))
                           for _ in range(rng.randrange(4))] for pair in combinations(range(n), 2)}
            lengths.append(dfs(n, data))
    assert max(lengths) >= 10
    print(len(lengths), "deterministic DFS examples")
    # For every possible path order, compatible signs close it to a cycle.
    total = 0
    for order in permutations(range(5)):
        for labels in product((-1, 1), repeat=5):
            links = [(order[i-1], labels[i-1], order[i], -labels[i]) for i in range(5)]
            assert all(links[i][2] == links[(i+1) % 5][0]
                       and links[i][3] == -links[(i+1) % 5][1] for i in range(5))
            total += 1
    print(total, "signed closing patterns")


if __name__ == "__main__":
    main()
