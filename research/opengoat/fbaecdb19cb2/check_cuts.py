"""Exact finite checks of the forced-cut multiplicity theorem. Python 3.

For small graphs enumerate every legal retained sequence to the indicated
depth, and every bit pattern. Also mix sequences adaptively using previous
answers. For the larger examples use specified diamond schedules.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from random import Random


def edge(x, y):
    assert x != y
    return tuple(sorted((x, y)))


def vertices(edges):
    return frozenset(v for e in edges for v in e)


def components(vs, edges):
    adj = defaultdict(list)
    todo = set(vs)
    for u, v in edges:
        assert u in todo and v in todo
        adj[u].append(v)
        adj[v].append(u)
    while todo:
        queue = [min(todo)]
        todo.remove(queue[0])
        for x in queue:
            for y in adj[x]:
                if y in todo:
                    todo.remove(y)
                    queue.append(y)
        yield frozenset(queue)


@lru_cache(maxsize=8192)
def largest(graph):
    vs = vertices(graph)
    assert list(components(vs, graph)) == [vs]
    nonbridges = frozenset(e for e in graph
                           if next(components(vs, graph-{e})) == vs)
    parts = sorted(components(vs, nonbridges), key=len, reverse=True)
    if len(parts[0]) < 3 or (len(parts) > 1 and len(parts[0]) == len(parts[1])):
        return None
    return frozenset(e for e in nonbridges if set(e) <= parts[0])


@lru_cache(maxsize=16384)
def structure(start, goal, deleted):
    lost = start-goal
    inside = vertices(goal)
    assert deleted <= lost
    old = vertices(lost)
    gone, ports = old-inside, old & inside
    b = len(ports)
    assert gone == vertices(start)-inside
    assert all(sum(x in e for e in lost) == 1 for x in ports)
    before = list(components(old, lost))
    assert all(len(part & ports) >= 2 for part in before)
    c = len(before)
    after = list(components(old, lost-deleted))
    assert len(after) == b
    assert all(len(part & ports) == 1 for part in after)
    assert b-c <= len(deleted) <= len(lost)-len(gone)
    assert 2*len(lost) <= 3*len(gone)+b
    return b, c, after


def projection(start, goal, record, charge):
    """Compute the boundary values without choosing any unqueried cycle bits."""
    b, c, after = structure(start, goal, frozenset(record))
    adjusted = {v: charge[v] for v in vertices(goal)}
    for part in after:
        (p,) = part & adjusted.keys()
        bit = sum(charge[v] for v in part)
        for (u, v), t in record.items():
            if (u in part) != (v in part):
                bit += t
        adjusted[p] = bit % 2
    assert sum(adjusted.values()) % 2 == 1
    return (goal, tuple(sorted(adjusted.items()))), b-c


def flow(start, goal, record, charge):
    """Independent construction by solving on a tree of the surviving graph."""
    adj = defaultdict(list)
    for u, v in sorted(start-record.keys()):
        adj[u].append(v)
        adj[v].append(u)
    root = min(vertices(goal))
    order = [root]
    parent = {root: None}
    for v in order:
        for w in adj[v]:
            if w not in parent:
                parent[w] = v
                order.append(w)
    assert set(order) == vertices(start)
    labels = dict.fromkeys(start, 0)
    labels.update(record)
    rest = charge.copy()
    for (u, v), t in record.items():
        rest[u] ^= t
        rest[v] ^= t
    for v in reversed(order[1:]):
        p = parent[v]
        labels[edge(v, p)] = rest[v]
        rest[p] ^= rest[v]
        rest[v] = 0
    assert rest[root] == 1
    adjusted = charge.copy()
    for (u, v) in start-goal:
        adjusted[u] ^= labels[u, v]
        adjusted[v] ^= labels[u, v]
    assert all(not adjusted[v] for v in vertices(start)-vertices(goal))
    return {v: adjusted[v] for v in vertices(goal)}


def forced_cuts(start, key, trace, charge):
    """Verify every separating pivot using only target charges and earlier answers."""
    goal, entries = key
    target = dict(entries)
    lost = start-goal
    old = vertices(lost)
    walked = {}
    forced = 0
    for e, value in trace:
        u, v = e
        parts = components(old, lost-walked.keys()-{e})
        shore = next(x for x in parts if u in x)
        if v not in shore:
            bit = sum(charge[w] ^ target.get(w, 0) for w in shore)
            for (p, q), a in walked.items():
                if (p in shore) != (q in shore):
                    bit += a
            assert bit % 2 == value
            forced += 1
        walked[e] = value
    return forced


def sequences(g, length, prefix=(), current=None):
    if current is None:
        current = largest(g)
    if len(prefix) == length:
        yield prefix
        return
    for e in sorted(current):
        child = largest(g-{e})
        if child and child <= current:
            yield from sequences(g-{e}, length, prefix+(e,), child)


def test(graph, schedules, trials):
    assert all(sum(v in e for e in graph) == 3 for v in vertices(graph))
    first = largest(graph)
    assert first and schedules
    s = len(schedules[0])
    charge = {v: int(v % 3 == 2) for v in vertices(first)}
    charge[min(charge)] ^= 1 - sum(charge.values()) % 2
    offers = defaultdict(set)
    checked = 0
    summary = Counter()

    def examine(bits, pick):
        nonlocal checked
        trace, schedule = [], ()
        here, graph_now = first, graph
        for bit in bits:
            e = pick(schedule)
            assert e in here
            graph_now = graph_now-{e}
            child = largest(graph_now)
            assert child and child <= here
            here = child
            trace.append((e, bit))
            schedule += (e,)
        key, saving = projection(first, here, dict(trace), charge)
        assert flow(first, here, dict(trace), charge) == dict(key[1])
        assert forced_cuts(first, key, trace, charge) == saving
        checked += 1
        return key, saving

    for seq in schedules:
        for j in range(s):
            offers[seq[:j]].add(seq[j])
        counts = Counter()
        for bits in product(range(2), repeat=s):
            key, saving = examine(bits, lambda prefix: seq[len(prefix)])
            counts[key] += 1
        assert set(counts.values()) == {2**(s-saving)}
        assert len(counts) == 2**saving
        summary[saving] += 1

    rng = Random(49)
    for _ in range(trials):
        # A pivot is chosen once per node of the actual binary search tree.
        policy = {}
        counts = Counter()
        for bits in product(range(2), repeat=s):
            def pick(prefix):
                k = bits[:len(prefix)]
                if k not in policy:
                    policy[k] = rng.choice(sorted(offers[prefix]))
                return policy[k]
            key, saving = examine(bits, pick)
            counts[key] += 1
            assert counts[key] <= 2**(s-saving)
        assert sum(counts.values()) == 2**s
    print(len(vertices(graph)), s, len(schedules), trials, checked, sorted(summary.items()))


def clique(n, start=0):
    return frozenset(combinations(range(start, start+n), 2))


def prism(k):
    return frozenset([edge(i, i+k) for i in range(k)] +
                     [edge(i+a, (i+1) % k+a) for i in range(k) for a in (0, k)])


def with_bridge(graph):
    out = set(graph)
    i = max(vertices(graph)) + 1
    u, v = min(graph)
    out.remove((u, v))
    out.update(clique(4, i+2)-{(i+2, i+3)})
    out.update([edge(i, u), edge(i, v), (i, i+1), (i+1, i+2), (i+1, i+3)])
    return frozenset(out)


def diamonds(k):
    graph = set(prism(k+1))
    short, full = [], []
    for u in range(k):
        v = u + k+1
        graph.remove((u, v))
        start = 2*(k+1) + 6*u
        p, q, a, b, c, d = range(start, start+6)
        graph.update(edge(i, j) for i, j in [
            (u, p), (p, q), (q, v), (p, a), (q, b),
            (a, c), (c, d), (d, b), (a, d), (b, c)])
        short.append((p, a))
        full.extend([(a, d), (b, c), (p, a)])
    return frozenset(graph), tuple(short), tuple(full)


def main():
    print("order depth fixed adaptive histories fixed_by_saving")
    bip = frozenset(product(range(3), range(3, 6)))
    for g, s in [(clique(4), 2), (bip, 3), (prism(3), 3), (prism(4), 3),
                 (with_bridge(prism(5)), 3)]:
        test(g, list(sequences(g, s)), 32)
    g, short, full = diamonds(4)
    for seq in (short, full):
        test(g, [seq], 0)


if __name__ == "__main__":
    main()
