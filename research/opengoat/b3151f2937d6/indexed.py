"""Generate the indexed cubic parity formula. Python 3, no dependencies."""
from itertools import product
from sys import argv


def edge(x, y):
    assert x != y
    return (x, y) if x < y else (y, x)


def grid(t):
    """Expand each vertex of the torus to one four-cycle N,E,S,W."""
    if t < 3:
        raise ValueError("the side must be at least three")

    def v(i, j, k):
        return 4*((i % t)*t + j % t) + k

    edges = set()
    for i, j in product(range(t), repeat=2):
        for k in range(4):
            edges.add(edge(v(i,j,k), v(i,j,(k+1) % 4)))
        edges.add(edge(v(i,j,1), v(i,j+1,3)))
        edges.add(edge(v(i,j,2), v(i+1,j,0)))
    assert len(edges) == 6*t*t
    return sorted(edges)


def forbidden(variables, bits):
    return frozenset(-x if b else x for x, b in zip(variables, bits))


def fan(xs, index):
    m = len(xs) - 1
    assert m >= 4 and m % 2 == 0
    assert 0 <= index < 2**((m-2)//2)
    for i in range(1, m):
        for bits in product(range(2), repeat=3):
            if 0 < sum(bits) < 3:
                yield forbidden([xs[0], xs[i], xs[i+1]], bits)
    yield frozenset((xs[0], xs[1], -xs[m]))
    for j in range((m-2)//2):
        i = 2 + 2*j + ((index >> j) & 1)
        yield frozenset((xs[1], xs[i], -xs[m]))


def vertex(ports, charge):
    for bits in product(range(2), repeat=len(ports)):
        if sum(bits) % 2 != charge:
            yield forbidden(ports, bits)


def layout(graph):
    width = 3 + 2*(len(graph)-1).bit_length()
    return {e: tuple(range(1+i*width, 1+(i+1)*width))
            for i, e in enumerate(sorted(graph))}


def formula(graph, odd):
    blocks = layout(graph)
    ports = {}
    for i, ((x,y), xs) in enumerate(blocks.items()):
        yield from fan(xs, i)
        ports.setdefault(x, []).append(xs[1])
        ports.setdefault(y, []).append(xs[-1])
    assert set(odd) <= ports.keys() and len(odd) % 2
    for v, vs in ports.items():
        assert len(vs) == 3
        yield from vertex(vs, int(v in odd))


def dimacs(t):
    graph = grid(t)
    ell = (len(graph)-1).bit_length()
    nvar = (3+2*ell)*len(graph)
    nc = (6*(1+2*ell)+1+ell)*len(graph) + 16*t*t
    print("p cnf", nvar, nc)
    count = 0
    for clause in formula(graph, {0}):
        assert len(clause) == 3
        print(*sorted(clause, key=abs), 0)
        count += 1
    assert count == nc


if __name__ == "__main__":
    if len(argv) != 2:
        raise SystemExit("usage: python3 indexed.py SIDE")
    dimacs(int(argv[1]))
