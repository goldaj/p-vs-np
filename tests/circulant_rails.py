"""Finite witness check of a separately Lean-proved circulant graph relabeling."""
from itertools import product

def check(n):
    v = list(product((0, 1), range(n)))
    def label(vertex):
        side, j = vertex
        column = (j - side) % n
        return (side ^ (column % 2), column)
    def edge(a, b):
        return frozenset((a,b))
    a = {edge(label((0,i)), label((1,(i+d)%n))) for i in range(n) for d in (0,1,2)}
    b = {edge((s,i),(s,(i+1)%n)) for s,i in v}
    b |= {edge((0,i),(1,i)) for i in range(n)}
    assert len({label(x) for x in v}) == 2*n
    return a == b

if __name__ == "__main__":
    assert all(check(n) for n in range(4, 65, 2))
    assert not check(5)
    print("31 even lengths 4–64: identical edge sets; odd length 5 rejects.")
