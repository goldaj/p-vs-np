"""An exact two-trial audit of the simplification policy, using Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import e, exp, log
from random import Random


def set_true(rows, lit):
    return {row - {-lit} for row in rows if lit not in row}


def simplify(rows, stats):
    """Stop at a contradiction, otherwise saturate units, subsumption and pure steps."""
    while True:
        if frozenset() in rows:
            return None
        unit = next((next(iter(c)) for c in rows if len(c) == 1), None)
        if unit is not None:
            stats["units"] += 1
            rows = set_true(rows, unit)
            continue
        binary = {c for c in rows if len(c) == 2}
        if binary:
            kept = {c for c in rows if len(c) == 2 or
                    all(frozenset(p) not in binary for p in combinations(c, 2))}
            assert kept == rows  # no repeated pair involving a decision
        signs = set().union(*rows)
        free = {v for v in signs if -v not in signs}
        if not free:
            return rows
        stats["pure"] += len(free)
        rows = {c for c in rows if free.isdisjoint(c)}


def connected(rows, anchor):
    graph = {}
    for c in rows:
        vs = set(map(abs, c))
        for v in vs:
            graph.setdefault(v, set()).update(vs)
    todo, seen = [anchor], set()
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(graph[v] - seen)
    return seen


def fixture(ell, seed):
    """A stable connected H, two signed trials and extra incident clauses."""
    rng = Random(seed)
    h = 16*ell + 6
    half = h//2
    H = set(range(1, h+1))
    base = {frozenset((i+1, 1+(i+1) % h, -(1+(i+2) % h))) for i in range(h)}
    # These eight triples make H unsatisfiable without an initial unit.
    base.update(frozenset(t) for t in product((1, -1), (2, -2), (3, -3)))
    rows = set(base)
    ids = iter(range(h+1, h+4*ell+1))
    def fresh():
        return next(ids)*rng.choice([-1, 1])
    pairs = list(range(1, half+1))
    rng.shuffle(pairs)
    def attach(lit):
        i = pairs.pop()
        rows.add(frozenset([lit, rng.choice([-i, i]), rng.choice([-1, 1])*(i+half)]))
    trials = []
    for _ in range(2):
        z, a = [fresh() for _ in range(ell)], [fresh() for _ in range(ell)]
        for i in range(ell):
            rows.add(frozenset([-z[i], z[i+1] if i+1 < ell else -z[0], a[i]]))
            attach(-a[i])
        attach(z[0])
        for lit in a+z:
            if rng.randrange(3):
                attach(lit*rng.choice([-1, 1]))
        trials.append((z, a))
    assert len(H) > .6*(len(H)+4*ell)
    return rows, trials, base, H


def run(ell, seed, stats):
    rows, trials, base, H = fixture(ell, seed)
    def visit(f, trial, step):
        stats["nodes"] += 1
        assert f is not None and base <= f
        group = connected(f, 1)
        assert H <= group
        if trial == len(trials):
            return Fraction(1)
        for i in range(trial, len(trials)):
            z, a = trials[i]
            start = step if i == trial else 0
            assert set(map(abs, z+a[start:])) <= group
        z, a = trials[trial]
        question = a[step] if step < ell else z[0]
        signs = set().union(*f)
        assert {question, -question} <= signs
        out = Fraction(0)
        for bit in (False, True):
            stats["arcs"] += 1
            before = stats["units"]
            next_f = simplify(set_true(f, question if bit else -question), stats)
            if step == ell and bit:
                assert next_f is None and stats["units"] > before
                stats["closed"] += 1
                continue
            assert next_f is not None and stats["units"] == before
            if bit or step == ell:
                out += visit(next_f, trial+1, 0)/2
            else:
                out += visit(next_f, trial, step+1)/2
        return out
    prob = visit(simplify(rows, stats), 0, 0)
    assert prob == (1-Fraction(1, 2**(ell+1)))**len(trials)
    stats["fixtures"] += 1


def check_bounds():
    assert .04*log(480) < 1
    assert .1*log(20*e) < 3.8*1.5*.1*.9**2
    assert log(3) < 3.8*3*.2*.7*.9
    assert 1-exp(-3.8*1.5*.6**2) > .85
    assert (7/8)**5*(2-exp(-15/7)) < 1
    assert 2 < 2.4 < 3*.85
    assert .01*log(3) < 1


if __name__ == "__main__":
    check_bounds()
    stats = Counter()
    for ell in range(3, 10):
        for seed in range(3):
            run(ell, seed, stats)
    print(dict(sorted(stats.items())))
