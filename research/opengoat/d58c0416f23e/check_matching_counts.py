"""Compare exact exception enumeration with brute-force support colourings."""
from itertools import combinations, product
from random import Random

def brute(n, orders):
    result = 0
    for z in product((0, 1), repeat=n):
        if all(sum((z[u] ^ z[v]) != (j == mark)
                   for j, (u, v) in enumerate(edges)) in (0, 2)
               for edges, mark in orders):
            result += 1
    return result

def count(n, orders):
    choices = [tuple([()]+list(combinations(range(len(edges)), 2)))
               for edges, _ in orders]
    total = 0
    for exceptions in product(*choices):
        adj = [[] for _ in range(n)]
        for (edges, mark), E in zip(orders, exceptions):
            for j, (u, v) in enumerate(edges):
                value = (j == mark) ^ (j in E)
                adj[u].append((v, value))
                adj[v].append((u, value))
        z = [None] * n
        components = 0
        ok = True
        for u in range(n):
            if z[u] is not None:
                continue
            components += 1
            z[u] = 0
            stack = [u]
            while stack and ok:
                v = stack.pop()
                for w, p in adj[v]:
                    wanted = z[v] ^ p
                    if z[w] is None:
                        z[w] = wanted
                        stack.append(w)
                    elif z[w] != wanted:
                        ok = False
                        break
            if not ok:
                break
        if ok:
            total += 1 << components
    return total

rng = Random(20261216)
cases = 0
for n in (2, 4, 6, 8, 10):
    for r in (1, 2, 3):
        for _ in range(24):
            orders = []
            for _ in range(r):
                order = list(range(n))
                rng.shuffle(order)
                edges = tuple(zip(order[::2], order[1::2]))
                orders.append((edges, rng.randrange(n // 2)))
            assert count(n, orders) == brute(n, orders)
            cases += 1
print(f"{cases} seeded systems, all counts agree with brute force")
