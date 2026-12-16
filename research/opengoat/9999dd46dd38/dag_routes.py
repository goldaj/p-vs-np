"""Find a reserved path and any fixed number of mutually compatible escape routes.

Vertices are numbered 0, ..., n-1 in arbitrary order. A successful answer is a
tuple of vertex paths, the reserved one first, then one per source in input order.
The only forbidden intersections are between the first path and any other path.
"""

from collections import deque


def _rank(graph):
    n = len(graph)
    indegree = [0] * n
    for edges in graph:
        for w in edges:
            if not 0 <= w < n:
                raise ValueError("vertex out of range")
            indegree[w] += 1
    ready = deque(v for v, d in enumerate(indegree) if d == 0)
    rank = [-1] * n
    count = 0
    while ready:
        v = ready.popleft()
        rank[v] = count
        count += 1
        for w in graph[v]:
            indegree[w] -= 1
            if indegree[w] == 0:
                ready.append(w)
    if count != n:
        raise ValueError("the graph must be acyclic")
    return rank


def find_routes(graph, a, b, z, sources):
    """Return a witness or None. graph[v] is an iterable of successors."""
    graph = tuple(tuple(edges) for edges in graph)
    n = len(graph)
    sources = tuple(sources)
    terminals = (a, b, z) + sources
    if len(set(terminals)) != len(terminals) or any(
        not 0 <= v < n for v in terminals
    ):
        raise ValueError("a, b, z and the sources must be distinct vertices")
    rank = _rank(graph)
    start = (a,) + sources
    goal = (b,) + (z,) * len(sources)
    done = (None,) * len(start)
    parent = {start: None}
    todo = deque([start])
    while todo:
        tips = todo.popleft()
        if tips == done:
            paths = [[v] for v in start]
            moves = []
            while tips != start:
                tips, index, vertex = parent[tips]
                if vertex is not None:
                    moves.append((index, vertex))
            for index, vertex in reversed(moves):
                paths[index].append(vertex)
            return tuple(tuple(p) for p in paths)

        # A finished tip must wait for its own turn, even at b or z.
        index = min((i for i, v in enumerate(tips) if v is not None),
                    key=lambda i: rank[tips[i]])
        v = tips[index]
        candidates = (None,) if v == goal[index] else graph[v]
        for w in candidates:
            if w is not None:
                if index == 0 and w in tips[1:]:
                    continue
                if index != 0 and w == tips[0]:
                    continue
            nxt = tips[:index] + (w,) + tips[index + 1:]
            if nxt not in parent:
                parent[nxt] = (tips, index, w)
                todo.append(nxt)
    return None
