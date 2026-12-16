"""Exact finite checks for the L+2 construction. Python 3.10+ standard library."""
from collections import Counter


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def vertex(colour, i):
    return colour, i


def A(i):
    return vertex("A", i)


def B(i):
    return vertex("B", i)


def C(i):
    return vertex("C", i)


def schedule(lag, stop):
    """Return three seeds, then triples (new tip, parent, parent) in time order."""
    require(lag >= 4, "lag must be at least four")
    q, p, w = A(-lag-1), A(-lag), A(1-lag)
    r, s = B(-lag-1), B(-lag)
    u, v = C(-lag-1), C(-lag)
    seeds = {q: 1, p: 0, r: 0}
    steps = [(u, p, r), (v, p, r), (s, q, u), (w, s, v)]
    steps.extend((B(i), q, u) for i in range(1-lag, 1))
    steps.extend((C(i), w, B(0)) for i in range(1-lag, 1))
    steps.extend((A(i), r, C(0)) for i in range(2-lag, 1))
    for k in range(1, stop+1):
        steps.extend([
            (C(k), A(k-1), B(k-lag)),
            (B(k), A(k-2), C(k-lag)),
            (A(k), B(k), C(k)),
        ])
    return seeds, steps


def verify(lag, stop):
    labels, steps = schedule(lag, stop)
    neighbours = {x: set() for x in labels}
    prescribed = set()
    for tip, x, y in steps:
        require(x in labels and y in labels and tip not in labels, (tip, x, y))
        require(len({x[0], y[0], tip[0]}) == 3, ("shore", tip, x, y))
        labels[tip] = -labels[x] - labels[y]
        neighbours[tip] = {x, y}
        neighbours[x].update((y, tip))
        neighbours[y].update((x, tip))
        prescribed.add(tuple(sorted((tip, x, y))))

    m = lag + 2 + stop
    require(Counter(x[0] for x in labels) == {"A": m, "B": m, "C": m}, "unbalanced")
    require(len(prescribed) == 3*m-3, "charge count")
    actual = {(a, b, c)
              for a in labels if a[0] == "A"
              for b in neighbours[a] if b[0] == "B"
              for c in neighbours[a] & neighbours[b]}
    require(actual == prescribed, (lag, "triangles", actual ^ prescribed))
    for tip, x, y in steps:
        require(neighbours[tip] & neighbours[x] == {y}, ("shared tip edge", tip, x))
        require(neighbours[tip] & neighbours[y] == {x}, ("shared tip edge", tip, y))

    require(all(labels[B(i)] + labels[C(i)] == -1 for i in range(1-lag, 1)), "crossings")
    require(labels[A(-1)] == labels[A(0)] == 0, "initial conditions")
    # Recover the numerator of the formal generating series directly from labels.
    seq = [0] + [-labels[A(i)] for i in range(1, stop+1)]
    for k in range(1, stop+1):
        value = seq[k] - seq[k-1] - (seq[k-2] if k >= 2 else 0)
        if k >= lag:
            value += seq[k-lag]
        require(value == int(k <= lag), ("coefficient", lag, k))
        require(seq[k] > seq[k-1], ("no growth", lag, k))
    return len(actual), seq[1:lag+1]


def offsets(lag):
    """Return all possible tail triangles, represented by AB, AC, BC offsets."""
    triples = {(u, v, v-u) for u in (1-lag, 2, 0) for v in (1, 2-lag, 0)
               if v-u in (lag, -lag, 0)}
    require(triples == {(1-lag, 1, lag), (2, 2-lag, -lag), (0, 0, 0)}, triples)


def boundary(lag):
    """Check all added edges with two pre-existing endpoints."""
    seeds, steps = schedule(lag, lag+2)
    ns = {x: set() for x in seeds}
    cross = []
    for tip, x, y in steps:
        if tip[1] > 0 and x[1] <= 0 and y[1] <= 0:
            require(y not in ns[x] and not ns[x] & ns[y], ("boundary", x, y))
            cross.append((x, y))
        ns[tip] = {x, y}
        ns[x].update((y, tip))
        ns[y].update((x, tip))
    require(cross == [(A(0), B(1-lag)), (A(-1), C(1-lag)), (A(0), C(2-lag))], cross)
    return cross


if __name__ == "__main__":
    for length in range(4, 101):
        offsets(length)
        boundary(length)
        verify(length, 0)
        count, initial = verify(length, 4*length + 8)
        if length in (5, 7):
            print("L", length, "first -A values", initial, "triangles", count)
    print("All 97 lengths passed, including every triangle and every shared edge.")
