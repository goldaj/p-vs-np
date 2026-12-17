# Interval disagreement sets: minimum-weight robust conjunctions

This is a repository-only algorithmic note, not a Lean certificate, OpenGoat submission, or unrestricted complexity result.

Given a labeled Boolean table, first restrict possible literals to coordinates on which every positive row has the same value. Renumber this retained set respecting the supplied order. For each negative row b, let D_b contain the retained coordinates where b disagrees with that common value. A conjunction rejects b after any at most k input-bit flips if and only if it chooses at least k+1 coordinates from D_b: fewer disagreements can all be erased, whereas k flips cannot erase k+1. This is negative-side robustness only. A nonempty conjunction cannot guarantee accepting every positive after one adversarial bit flip in a chosen coordinate.

## Polynomial special case

Suppose each nonempty D_b is an interval [L,R] in the retained order. An empty set with a positive demand makes the instance infeasible. Each selected coordinate i has rational weight w_i. Put s_0=0 and let s_i be the prefix count of chosen coordinates. Solve the rational linear program:

* 0 <= s_i - s_(i-1) <= 1, for 1 <= i <= m.
* s_R - s_(L-1) >= q_b, for each interval [L,R] with lower demand q_b.
* Minimize sum_i w_i (s_i - s_(i-1)).

One can also include integer upper bounds on interval counts, a prescribed total number chosen, or fixed inclusion/exclusion of an individual coordinate. All constraints are still inequalities on the difference of two prefix variables. With both lower and upper bounds, feasibility alone is a negative-cycle check on the graph of difference constraints. Source-to-vertex shortest-path distances with zero-weight source edges are integer and may be shifted to set s_0=0.

## Why the linear program is exact

At any vertex of the feasible polytope, make an undirected graph on the prefix variables by connecting the endpoints of every tight difference constraint. If a connected component does not contain 0, adding the same sufficiently small signed perturbation to every variable in that component preserves all tight equalities and does not exhaust any of the finitely many strict slacks. This yields a line segment through the vertex, impossible. The tight graph is therefore connected. Along its paths from s_0=0, each tight difference has an integer right-hand side, so all s_i are integers. The step bounds force every step to be 0 or 1. The polytope is bounded by the step constraints; when nonempty a rational linear programming algorithm can obtain an optimal vertex. One can enforce a deterministic lexicographic choice on the optimal face with polynomially many optimizations if necessary.

General disagreement sets are not covered by this argument. When an order has bounded overlap b across every cut and demands are at most q, a separate exact dynamic program uses one remaining-demand counter in 0..q per active set. Each selected literal decrements its active counters (floored at zero); a set may close only with zero residual. The state bound is (q+1)^b if the constraints newly starting and ending at a coordinate are initialized and finalized inside each transition, not stored beyond their cut. This does not imply a polynomial bound when b grows with the input size.
