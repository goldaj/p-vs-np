"""Audit local transitions after a first query in a seven-bit block.

The outside can send a unit to a port compatible with the maintained model.
The search allows any further coordinate query in that model, either pure
substitution when available, subsumption, local unit propagation, and saving
a disconnected part with its current satisfying values. External clauses
other than units can only withhold a local pure step or a split, so the
enumeration deliberately allows extra steps.
"""
from collections import Counter
from functools import lru_cache

from check_boundary import F, V, chosen, majority, models, restrict, variables


def components(f):
    left = set(variables(f))
    while left:
        group = {min(left)}
        while True:
            new = group.copy()
            for c in f:
                if variables([c]) & group:
                    new.update(variables([c]))
            if new == group:
                break
            group = new
        left.difference_update(group)
        yield frozenset(group)


def close(f):
    trail = set()
    while True:
        units = {next(iter(c)) for c in f if len(c) == 1}
        if not units:
            break
        assert not any(-a in units for a in units)
        trail.update(units)
        f = restrict(f, units)
    return f, trail


def signed(vs, word):
    return frozenset(x for x in word if abs(x) in vs)


@lru_cache(maxsize=None)
def filter_models(f, pins):
    """Test votes in the unit-closed formula, keeping the values of its units."""
    g, units = close(f)
    votes = set()
    # Six variables can be visible only immediately after the first pin.
    if len(variables(g)) == 6:
        votes.update(majority(g) or ())
    candidates = []
    for w in models(f, V - variables([pins])):
        assert set(units) <= w
        if votes <= w:
            candidates.append(w | pins)
    return votes, candidates


def explore(t):
    initial = chosen(t)
    checked = set()
    counts = Counter()

    def step(f, pins, model):
        key = (f, pins, model)
        if key in checked:
            return
        checked.add(key)
        assert pins <= model and len(model) == 7
        assert all(c & model for c in f)
        votes, words = filter_models(f, pins)
        assert votes <= model and model in words
        assert all(w in original and (1 in w) == bool(t) for w in words)
        counts["with_votes" if votes else "forced"] += 1
        vs = variables(f)
        gone = variables([pins])
        assert vs.isdisjoint(gone)

        def fix(x, action):
            counts[action] += 1
            step(restrict(f, {x}), pins | {x}, (model - {-x}) | {x})

        # Every unassigned port may receive a matching unit. This is the
        # only way outside clauses can directly subsume a local clause.
        for x in signed({1, 2} - gone, model):
            if frozenset([x]) not in f:
                counts["outside_unit"] += 1
                step(f | {frozenset([x])}, pins, model)

        for x in signed(vs, model):
            fix(x, "unit" if frozenset([x]) in f else "query")
        lits = {x for c in f for x in c}
        for x in lits:
            if -x not in lits:
                fix(x, "pure_change" if x not in model else "pure_same")
        for c in f:
            if any(d < c for d in f):
                counts["subsumption"] += 1
                step(f - {c}, pins, model)
        for group in components(f):
            counts["save"] += 1
            saved = signed(group, model)
            step(restrict(f, saved), pins | saved, model)

    for x in initial:
        step(restrict(F, {x}), frozenset([x]), initial)
    print(f"label={t} states={len(checked)} {dict(sorted(counts.items()))}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    original = models(F, V)
    for value in (0, 1):
        explore(value)
