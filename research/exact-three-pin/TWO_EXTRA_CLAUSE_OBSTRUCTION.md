# Two extra clauses do not suffice on at most twice the width

**Claim.** For integers k ≥ 3 and k ≤ n ≤ 2k, an exact-width-k CNF on n distinct Boolean variables with only the all-zero model has at least n+3 clauses. Distinct variables are required inside each clause. There is no occurrence-bound assumption. This extends a small obstruction used in the [width-three analysis](GLOBAL_CLAUSE_MINIMUM.md), not the sharp degree-five minimum to arbitrary widths. Mathematical proof and finite cross-check, not a Lean or OpenGoat verdict.

## Mandatory clauses and the two positive blocks

Describe a clause by its forbidden partial assignment. For each vertex v, the singleton model candidate {v} must be excluded by a separate clause prescribing v=1 and k−1 other bits to zero. These n clauses exclude neither all-ones nor any vector with exactly one zero. With at most two extras, all-ones requires an all-positive cube. Using only one would leave at least k single-zero vectors that this cube does not cover, whereas a further cube with a fixed zero can cover at most one. Thus both extras are all-positive and their sets A and B are disjoint (otherwise one zero at an intersection survives). The case n<2k is impossible; otherwise A and B partition the vertices.

Draw v→u for every fixed zero u in the singleton cube for v. The resulting graph has outdegree k−1 at every vertex. The vertex set of a directed cycle avoids all singleton cubes. It must therefore contain A or B. In particular there are no digons. An arbitrary support avoids the singleton cubes exactly when each of its vertices has an outgoing neighbor in the support.

## Width at least four

The digon-free graph on 2k vertices with outdegree k−1 leaves exactly k unoriented pairs. Their mean incidence per vertex is one. If a vertex v has no unoriented pair, and there is no triangle, all outgoing edges from its outneighbors must remain inside that outneighborhood (an edge to an inneighbor would close a directed triangle). The outneighborhood has size k−1, so that is impossible. Every vertex therefore has exactly one unoriented pair. Now each outneighbor must point to all other outneighbors, since only v's one nonneighbor could receive its additional outgoing edge. This forces a digon for k−1≥2. Hence a directed triangle exists; its three vertices cannot contain either k-set. Contradiction.

## Width three

At most one directed triangle can contain any particular vertex v: only its own block is eligible. If v has no nonneighbor, each of its two outneighbors must send an edge to an inneighbor of v (there is only one possible other outneighbor as an internal target). This gives two distinct triangles through v, forbidden. Thus every vertex again has exactly one nonneighbor. If v belongs to no directed triangle, each of its two outneighbors must point to the other, since there is just one possible external target and no edge back to v. This is a digon. Consequently both blocks are directed triangles.

Every vertex now has exactly one crossing edge in and out. These edges must form a single alternating 6-cycle (there is no 2-cycle). Name it a0 → b0 → a1 → b1 → a2 → b2 → a0. To avoid a mixed triangle the block A must orient a0 → a1 → a2 → a0 and block B must orient b0 → b1 → b2 → b0. But then a0 → b0 → b1 → a2 → a0 is a mixed 4-cycle containing neither block. Contradiction.

[Finite cross-check](check-width-three-two-blocks.js): 14,490 digon-free outdegree-two orientations with A and B fixed. All were excluded by a support of size 3 (14,210) or size 4 (280), taking the first counterexample mask in numeric order. This validates only the six-vertex case. [Tovey's bounded-occurrence reductions](https://doi.org/10.1016/0166-218X(84)90081-7) motivate the gadget setting but are not used in the proof.