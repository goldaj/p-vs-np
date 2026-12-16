# Eliminating the tight triangle of all-positive extras

This refines the [uniform pinning lower bound](UNIFORM_LOWER_BOUND.md). It rules out one branch of three extra clauses for width three, not all such pinning gadgets.

Assume that the three extra forbidden cubes are all-positive triples whose pairwise intersections are one each and whose triple intersection is empty. Their terminal union A has six elements. Label it 0,…,5 so the triples are `{0,1,3}`, `{0,2,4}`, `{1,2,5}`. There are six hitting pairs and 45 total hitting subsets. For each hitting pair S, if the gadget pins all bits, mandatory-cube closure from S must reach all variables. The [first-terminal argument](UNIFORM_LOWER_BOUND.md) injects the six pairs into the six terminals by taking the first added terminal, so each terminal is first for some pair.

## Contracting auxiliary dependencies

For any v in A, expand its fixed two mandatory dependencies through outside vertices only, stopping at terminals. Any cycle encountered through outside dependencies would make v unable to fire before a new terminal is added: each outside activation needs its dependencies already active. Since v is first for some pair S, its expansion is acyclic. Its terminal frontier is exactly S. It is contained in S because every dependency must have been present before v fired. It has at least two elements because either both direct dependencies are terminals and distinct, or some sink outside vertex has two distinct terminal dependencies. Thus the expansion contracts to a single fixed hitting pair N'(v) on A, not containing v.

For an arbitrary initial terminal zero set Z, these acyclic expansions give the same closure on A as the contracted rules: outside prerequisites evaluate as AND of their fixed terminal frontiers. More explicitly, any contracted step can be realized by firing outside prerequisites in reverse topological order, while any original terminal addition has all frontier terminals earlier. Consequently a putative gadget on any n would induce a six-terminal closure system of exactly the type below. The auxiliaries cannot repair a failing core.

## Finite refutation

[TriangleCore.lean](TriangleCore.lean) enumerates all bijections of the six hitting pairs to the six terminals subject to no self-dependency. There are 68. For each, it verifies the existence of a hitting subset that does not close to the entire core in six rounds. Once a round leaves the set unchanged it is a fixed point; six rounds suffice for six vertices. Thus none of the 68 systems pins the bits. Lean 4.36.0 verified the two finite claims with `native_decide`, SHA-256 `61121341d30692df4b52fc89043bf8f2cbbf8ce7d88e3b82b4b06758781375b3`. The contraction proof above is analytic and is not included in the Lean check. No OpenGoat submission is asserted.
