"""Finite witness for coordinate bookkeeping. Not a PRG security test."""
from itertools import combinations, product
from math import isqrt


def prime(q: int) -> bool:
    return q >= 2 and all(q % k for k in range(2, isqrt(q) + 1))


def eval_poly(coeffs: tuple[int, ...], x: int, q: int) -> int:
    result = 0
    for coefficient in reversed(coeffs):
        result = (result * x + coefficient) % q
    return result


def audit(rows: int, arity: int) -> dict[str, int]:
    q = next(q for q in range(max(2, rows), max(3, 2 * rows)) if prime(q))
    assert 1 <= arity <= rows
    graphs = [frozenset(i * q + eval_poly(coeffs, i, q) for i in range(rows))
              for coeffs in product(range(q), repeat=arity)]
    assert len(set(graphs)) == q ** arity
    assert all(len(s) == rows and min(s) >= 0 and max(s) < rows * q for s in graphs)
    compared = worst = 0
    for v, w in combinations(graphs, 2):
        overlap = len(v & w)
        assert overlap <= arity - 1
        worst = max(worst, overlap)
        compared += 1
    return dict(rows=rows, field=q, coefficients=arity, seed_slots=rows * q,
                output_slots=len(graphs), comparisons=compared, max_overlap=worst)


if __name__ == "__main__":
    for rows, arity in [(4, 3), (6, 3), (7, 3), (8, 3), (11, 2)]:
        print(audit(rows, arity))
