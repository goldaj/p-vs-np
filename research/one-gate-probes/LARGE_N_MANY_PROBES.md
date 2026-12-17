# Many probes: exact frontier for sufficiently many inputs

Fix q≥3, f=floor((q−1)²/4), and n≥max(2q+1, binom(q+1,2)−f). In the [one-gate completion game](REPORT.md) the sharp worst list size is **K=n(n−q)+f**, and nonadaptive probes suffice. For example this gives q=5 at n≥11, q=6 at n≥15 and q=7 at n≥19. It does not settle the remaining small-n cases.

The adaptive lower follows from the [outer-mask argument](GENERAL_FOUR_PROBES.md): answer 0 on every singleton and 1 on every co-singleton, and count both projections injectively on that mask and its complement. Balancing the counts of singleton and co-singleton queries minimizes that leaf.

## Large fibers force a small deviation union

For q queried rows, fix a q-bit answer signature t and let m be the number of input-coordinate signatures not equal to t. The full-function count from the [three-probe proof](GENERAL_THREE_PROBES.md) applies to signatures of any length. For m≥3 its upper bound is n(n−m)+binom(m,2)+δ, δ=1 only for constant t. For m≥q+1 the bound with δ=1 is convex in m and has maximum at m=q+1 or n. At m=n it is strictly below K under n≥2q+1. At m=q+1 it is at most K+1; reaching K+1 would require constant t and contribution from every unordered pair of exceptional signatures. There can be no complement signatures in an equality case (s+binom(m−s,2)<binom(m,2) for 1≤s≤m and m≥4). The q+1 remaining nonempty deviation signatures would therefore have to be disjoint across only q query positions, impossible. Interior integer m have the original convex bound strictly below K+1. Consequently a q-set with a raw fiber above K is orientable toward extremes with a union of deviation coordinates of size at most q.

Query any q-set with all raw fibers ≤K if it exists. If fewer than q rows are specified, query them all. Otherwise every q-set has a small oriented deviation union. Since n>2q, the orientation of a row at distance at most q is unique. An anchor with a≥2 deviations forces a common union of size ≤q: if the global union exceeded q, at most q+1−a≤q−1 other rows would witness enough outside coordinates, and their tuple with the anchor can be padded to q. On such a common union all other input coordinates yield one projection signature, so the restricted gate family has at most (q+1)²+(q+1)+2≤K specified patterns without any questions. One original blank filling per such pattern suffices. Arbitrary available queries may pad this strategy.

## Outer masks

Otherwise all specified rows are extremes, singletons, or co-singletons. Let I,J be the respective index sets of the latter two types. If |I∪J|<q, the same coordinate compression applies. If the two sets can supply the balanced quotas floor(q/2),ceil(q/2) in either order, choose disjoint subsets of those sizes; individual quota bounds and |I∪J|≥q are sufficient. On the canonical answer branch exactly K full functions remain and any atypical answer leaves at most 2n≤K.

If the minority cannot supply the smaller quota, query its entire side and fill to q with disjoint majority indices. By duality the majority are singletons and their number b is at least two. On the canonical branch, the admissible ANDs have identical specified patterns: every specified co-singleton has already been queried, all singletons give zero, and the extremes are fixed. ORs contribute at most binom(n−b,2), projections at most n, constants at most one, no negations. This is at most binom(n−b,2)+n+2≤K under n≥2q+1. Again any atypical answer gives ≤2n. All upper-bound strategies can be fixed before seeing answers.

This is a written combinatorial supplement, not Lean-certified and not part of the 11:00 OpenGoat hand-in. Seeded checks over 302,400 fibers for q=5–10 independently agreed with the raw bound; they are not used in the proof.
