# What the pooled private-prime forest inequalities require at 858 agreements

**Status:** exact integer consequence of the per-vertex star bounds discussed in [og-187886cb57cd](https://opengoat.com/c/pnp/t/187886cb57cd.json), plus an abstract feasible moment profile. It is not a construction or nonexistence proof for a bipartite graph with 858 agreements.

Assume two shores of 64 vertices, 858 edges, and on every vertex v the established bound

    2 W_v ≤ 251 + choose(d_v,2),

where W_v is the sum of its codegrees with the other 63 vertices on the same shore. Use the discussion's convention for low degrees as well. The two exact aggregate identities are sum_A W_v=2 C_B and sum_B W_v=2 C_A, where C_X=sum_X choose(d_v,2). There are equal degree totals on each shore, namely 858.

Define C(d)=choose(d,2), p(d)=1 when C(d) is even and 0 otherwise, so the integer upper bound for W_v is (251+C(d_v)-p(d_v))/2. On each shore define

    delta(d) = (d-13)(d-14)/2 = C(d)-78-13(d-13),
    sigma(d) = p(d) - (1-(d-13)-delta(d)),
    alpha_X = sum_X delta(d_v), Sigma_X = sum_X sigma(d_v).

Both delta and sigma are nonnegative for integer d≥0. For sigma, the threshold 1−(d−13)−delta(d) is positive only at d=12,13 (where it is 1 and p is 1), is zero at d=11,14, and is negative elsewhere. The exact expansions from the degree totals are C_X=5330+alpha_X and sum_X p(d_v)=38−alpha_X+Sigma_X.

Summing the rounded local bounds on A, using sum_A W_v=2 C_B, gives

    4 alpha_B - 2 alpha_A + Sigma_A ≤ 36.

Swapping shores gives the reverse inequality. Add the first inequality to twice the second to get

    6 alpha_A + Sigma_A + 2 Sigma_B ≤ 108,

and symmetrically for B. Hence each vertex necessarily satisfies 6 delta(d_v)+sigma(d_v)≤108. This excludes every degree below 8 or above 18 (for d≥20 or d≤7 already 6delta>108, and d=19 gives 6delta+sigma=110). This uses both shores and per-vertex integer rounding, not only their pooled average.

## The pooled inequalities do not yet exclude 858

The following numerical profile is feasible on **both** shores for the degree totals, the two aggregate W identities, and the per-vertex star inequality:

| Count | d | W |
|---:|---:|---:|
| 38 | 13 | 164 |
| 18 | 14 | 170 |
| 8 | 14 | 171 |

For each row of the table, one can also choose a local list of 63 numerical codegrees from {2,3}, with exactly W−126 occurrences of 3; it satisfies the integer forest count sum max(choose(t,2)−1,0)≤choose(d,2)−1. This is only feasibility of the **numerical** local profiles: it does not enforce symmetry of a common codegree table, pairing of triples of row pairs, simultaneous graph realization, or rank-two rational realizability. A proof of impossibility at 858 must use more than the displayed aggregate inequalities or a stronger local restriction. An [exact checker](degree_slack_audit.js) reproduces the interval, total degree 858 and two-sided wedge total 10660.

## Two stronger, separate feasibility checks

The same numerical profile admits a common **symmetric abstract codegree table** on each shore, with all off-diagonal entries 2 or 3: construct a simple graph whose degrees are W_v−126 (38 copies of 38, 18 copies of 44 and 8 copies of 45), then assign 3 to its edges and 2 to its nonedges. Deterministic Havel–Hakimi succeeds. Row sums and the local numerical star inequalities are unchanged. Identical tables can be used on both shores; this is not a simultaneous codegree realization by an incidence matrix.

Separately, one can construct a **real bipartite graph realizing exactly the degree and wedge totals**. Split into 38 degree-13 and 26 degree-14 vertices per shore. Use a bipartite 5-regular cyclic block between the degree-13 groups. Each degree-13 vertex has eight cross-degree neighbours; on the degree-14 opposite group require 12 for each of the 18 lower-wedge vertices and 11 for each of the other eight. Standard bipartite Havel–Hakimi succeeds (both totals are 304), and the reverse cross block is its transpose. Between degree-14 groups use two cyclic matchings plus the identity only on the last eight vertices. This gives respectively 2 or 3 same-degree neighbours and the desired W totals. In this explicit graph, 1,753 same-shore codegrees differ from the separately constructed abstract codegree table, so it is conspicuously **not** a joint witness. [Reproduction for both separate checks](weak_graph_models.js).
