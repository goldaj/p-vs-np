# A width-four, cap-eleven witness on seven variables

[Lean witness](WidthFourCapEleven.lean) · [Bounded integer program](search_cap11_n7.py).

There is an exact-width-four CNF on seven variables with 18 clauses, one satisfying assignment (all zeros), and occurrence profile (8,11,11,10,10,11,11). Lean 4.36 verifies the finite instance with kernel `decide`, checking all 128 assignments, all masks and the degree profile. The theorem uses only `propext`.

Search: 525 possible clauses (nonzero patterns across all four-element supports), cover every nonzero assignment, cap degrees at 11 and clause count at 18. SciPy 1.17 HiGHS returned a feasible incumbent at its 30-second limit. The bounded search did **not** prove optimality or infeasibility below 18. The general Fourier argument gives a lower bound of 17 clauses here; whether 17 is achievable at this size is not settled by this witness. Nor is the earlier cap-12 extension replaced: this seed does not satisfy its sufficient condition for repeatable splitting at cap 11. No OpenGoat submission.
