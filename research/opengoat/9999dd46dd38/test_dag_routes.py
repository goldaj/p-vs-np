"""Independent path-deletion oracle and exhaustive tests, Python 3.10+."""

import argparse
import itertools
import unittest

from dag_routes import find_routes


def deletion_oracle(graph, a, b, z, sources):
    """Enumerate a-b paths. Search backwards from z after deleting each path."""
    pred = [[] for _ in graph]
    for v, edges in enumerate(graph):
        for w in edges:
            pred[w].append(v)
    stack = [(a, {a})]
    while stack:
        v, blocked = stack.pop()
        if v != b:
            stack.extend((w, blocked | {w}) for w in graph[v] if w not in blocked)
            continue
        reached = {z} - blocked
        todo = list(reached)
        while todo:
            for u in pred[todo.pop()]:
                if u not in blocked and u not in reached:
                    reached.add(u)
                    todo.append(u)
        if reached.issuperset(sources):
            return True
    return False


def valid_witness(graph, a, b, z, sources, paths):
    if len(paths) != len(sources) + 1:
        return False
    for i, path in enumerate(paths):
        if not path or len(path) != len(set(path)):
            return False
        if (path[0], path[-1]) != ((a, b) if i == 0 else (sources[i-1], z)):
            return False
        if any(v not in graph[u] for u, v in zip(path, path[1:])):
            return False
    return all(set(paths[0]).isdisjoint(path) for path in paths[1:])


class RoutingTests(unittest.TestCase):
    def test_retiring_b_on_arrival_would_be_unsound(self):
        # a -> b <- u, b -> z. With the indicated numbering, a moves first.
        self.assertIsNone(find_routes([[2], [2], [3], []], 0, 2, 3, [1]))

    def test_retiring_z_on_arrival_would_be_unsound(self):
        self.assertIsNone(find_routes([[2], [2], [3], []], 1, 3, 2, [0]))

    def test_common_suffix_and_start_on_another_route(self):
        graph = [[4], [2], [3], [5], [], []]
        self.assertEqual(find_routes(graph, 0, 4, 5, [1, 2]),
                         ((0, 4), (1, 2, 3, 5), (2, 3, 5)))

    def test_avoid_a_source_on_a_shorter_reserved_path(self):
        graph = [[1, 2], [4, 5], [3], [4], [], []]
        self.assertEqual(find_routes(graph, 0, 4, 5, [1]),
                         ((0, 2, 3, 4), (1, 5)))

    def test_non_topological_numbering(self):
        graph = [[], [0], [1], [4], []]
        self.assertEqual(find_routes(graph, 3, 4, 0, [2]), ((3, 4), (2, 1, 0)))

    def test_no_escape_tasks(self):
        self.assertEqual(find_routes([[1], [2], []], 0, 2, 1, []), ((0, 1, 2),))

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            find_routes([[1], [0], []], 0, 1, 2, [])
        with self.assertRaises(ValueError):
            find_routes([[1], [], []], 0, 1, 2, [1])


def exhaustive(n):
    vertices = tuple(range(n))
    edges = tuple(itertools.combinations(vertices, 2))
    roles = []
    for a, b, z in itertools.permutations(vertices, 3):
        other = [v for v in vertices if v not in (a, b, z)]
        for k in range(len(other) + 1):
            roles.extend((a, b, z, U) for U in itertools.combinations(other, k))
    tested = positive = 0
    for mask in range(1 << len(edges)):
        graph = [[] for _ in vertices]
        for i, (v, w) in enumerate(edges):
            if mask & (1 << i):
                graph[v].append(w)
        for args in roles:
            expected = deletion_oracle(graph, *args)
            paths = find_routes(graph, *args)
            if expected != (paths is not None):
                raise AssertionError((graph, args, expected, paths))
            if paths is not None:
                if not valid_witness(graph, *args, paths):
                    raise AssertionError((graph, args, paths))
                positive += 1
            tested += 1
    return tested, positive


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--through", type=int, choices=range(3, 7), default=5)
    limit = parser.parse_args().through
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(RoutingTests)
    if not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful():
        raise SystemExit(1)
    for size in range(3, limit + 1):
        tested, positive = exhaustive(size)
        print(f"n={size}: {tested} cases, {positive} feasible, 0 discrepancies", flush=True)
