# Eleven clauses are necessary for the seven-variable degree-five pin

**Result.** For seven variables, a width-exactly-three CNF with three distinct variables in each clause, maximum variable degree five, and the sole model all zero needs at least eleven clauses. The ten-clause exclusion here is exhaustive finite computation with a completeness argument (not Lean). The [existing eleven-clause construction](PinsAtMostFive.lean) was actually checked in Lean, including sole model and degree profile [3,5,5,5,5,5,5]; it gives two spare occurrences on the designated pin.

## Enumeration reduction

View a clause as the three fixed bits of its falsifying cube. No cube has all three fixed bits zero. For each variable i, the assignment with just bit i set must be forbidden by a cube fixing i=1 and two distinct other bits to zero. Choose one such cube per variable. They are distinct. Encode these seven choices by an outdegree-two directed graph: i points to its two zero partners. After a relabeling its first adjacency mask can be fixed to {1,2}; every graph still has a representative. A nonempty support T survives all seven chosen cubes iff every vertex of T has some out-neighbor in T. A vertex of indegree d already occupies 1+d clause slots, so indegree is at most four, and the remaining capacity is 4−d. Repeated clauses could be removed; the earlier nine-clause impossibility already excludes them as a way to pin.

Three extra cubes remain. At least one must fix three positive bits to cover the all-ones assignment. If only one did, the three assignments with a sole zero at one of its three vertices each need another cube. Any extra with a fixed zero can cover at most one such assignment, but there would be just two. Thus exactly two, or three, extra cubes fix all-positive bits.

## Three all-positive extras

No digon in the graph is allowed: the two-vertex support would survive and no positive triple can cover it. A directed triangle's three-set must itself be an extra (each such three-set survives). Enumerate all graphs with the degree condition and no digons. Force surviving triples as extras and subtract their capacities. Then scan the 127 nonempty masks and retain inclusion-minimal escaping supports not already covered by those extras. It suffices to cover the inclusion-minimal supports because all candidate extras are monotone positive cubes. At each search step try every feasible triple contained in the first remaining support, remove the supports it covers, and enforce exactly three distinct extras. The verifier visits **373,516 partial nodes and 306,024 full graphs** and finds no solution.

## Exactly two all-positive extras

A third, mixed-pattern cube can forbid no more than two digons and, if two, they must share a vertex: if it fixes two positive bits, it covers only their pair; if it fixes one, each pair it covers contains that bit, whose graph outdegree is exactly two. This justifies pruning reciprocal arcs accordingly. Two positive extras can intersect in at most one bit, since each common bit gives a distinct missing-one assignment that only the third extra could cover.

For every admissible graph and distinct pair of positive extras, check remaining capacities and scan **all** escaping support masks, not just minimal ones. For those not covered by the two positives, intersect the sets of bits consistently one and of bits consistently zero. A third mixed cube exists iff it selects three bits with spare capacity from the union of those sets, includes at least one of each sign and is compatible with every residual support. If the set of residual supports is empty, the sign pattern can be assigned arbitrarily with both signs. The verifier traverses **3,409,096 full graphs** and checks **552,209,644 capacity-eligible positive pairs**; no solution. The exact nine-clause argument and the eleven-clause Lean witness are separate references.

## Reproduce

`node no-ten-positive-three.mjs`

`cc -O3 no-ten-positive-two.c -o /tmp/no-ten-positive-two && /tmp/no-ten-positive-two`

Both are dependency-free, exact integer/mask computations. These results fix the clause minimum at seven variables under the degree cap. They do not prove a global eleven-clause lower bound for arbitrarily many variables, and are not an OpenGoat submission.
