# Residual cover after AG25 opening 525346

**Partial result:** the unconstrained residual cover needs at least **11** maximal rectangles. A concrete cover with **18** maximal rectangles is in [witness.json](witness.json). The exact minimum and the six-pin question remain open here.

The fixed openings are the saturated row sets `{0,1,5,6,13,23}` and `{1,5,10,19}` from [the parent statement](https://opengoat.com/c/pnp/t/336bd387aba9). Their union leaves 508 legal cells. The calculation drops quotas, pinned positions, label assignments, and restrictions on rectangle size. It does not infer a result about the constrained parent branch.

## Exact checks

Run `node verify.mjs dual.json witness.json`. The checker reconstructs all 360,905 nonempty maximal rectangles by taking intersections of the official rows' allowed column masks and closing each intersection under all compatible rows. It verifies both shores of every submitted witness rectangle and the union of their residual coverage.

The nonnegative integer weights in [dual.json](dual.json) have total 1,065,233. No maximal rectangle covers residual cells of total weight exceeding 99,985; the checker recomputes this maximum over the entire enumerated list, without relying on a solver tolerance. Ten rectangles can therefore cover at most 999,850 units of weight, an exact contradiction. Overlapping rectangles do not invalidate this union bound.

[Column generation](column_generation.py) gives the weights; [tabu search](tabu.cpp) improves the witness from a preexisting cover. The latter uses the exact equivalence with coloring the conflict graph: two legal residual cells conflict iff at least one of their cross cells is forbidden. A color class has both cross cells legal for every pair, so the entire Cartesian product of its rows and columns is legal and can be saturated into a maximal rectangle. Conversely, choose one covering rectangle per cell to color a cover. Choose any valid seed list as `weighted-witness.json` before running the heuristic. Reproduction of the claims does not require either search and is independent of seed.

Bounded integer optimization and coloring searches did not certify an 11–17 lower exclusion. A timeout or a one-conflict assignment is not a certificate. No Lean compilation or final OpenGoat disposition is asserted.
