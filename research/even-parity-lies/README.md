# Finding a positive coordinate in a nonzero even-parity word with lies

This independent note concerns coordinate queries to an unknown nonzero even-parity Boolean word of length N. At most e answers may be changed adversarially; a query may be repeated. The goal is to output one coordinate that is 1, not to recover the word. No OpenGoat desk claim or Lean theorem is made.

## Adaptive optimum for four cells

**Four cells require and suffice with 2e+2 queries.** More generally, for N≥4 the constructive upper bounds are (t+1)N−2 for e=2t and (t+1)N for e=2t+1. We do not claim optimality of those general upper bounds.

Query a coordinate of minimum score, where the score is its number of reported zeros minus its number of reported ones. Write the sorted scores as w₁≤…≤w_N, with a=w₂, δ=w₃−a, and h the number of entries among w₂,…,w_N equal to a+1. All the scores other than the minimum are nonnegative and differ by at most one. A decrement of a minimum leaves the other scores unchanged. An increment either keeps that coordinate at or below the old second score, or increments a tied minimum, leaving the other scores in a two-level range.

Let l be the number of reported ones. Any candidate word that avoids a minimum-score coordinate has mismatch count l plus the sum of its support scores. Its even nonempty support has at least two coordinates, all with nonnegative scores. Thus l+2a+δ>e certifies a 1 at the minimum. If the certificate is not available, then, with q queries already made,
q=Σwᵢ+2l≤(N−4)a+h+2e−2δ.
When δ=0, h≤N−3 and a≤floor(e/2). When δ=1, h=N−2 and a≤floor((e−1)/2). Substitution shows q is strictly below the stated upper horizon in both cases (N≥4). Therefore the greedy strategy succeeds at or before that horizon on every possible transcript.

For the lower bound on four cells, the first answer can be 0 and the adversary can place the target among the three weight-two supports on the other three coordinates. Each support then still has e possible lies, and all three must remain feasible to preclude a common 1. In this three-support subgame, querying any of the three coordinate labels either decreases one budget (reply 1, for the unique support omitting that coordinate), or the other two (reply 0). If the two smallest remaining budgets sum to s>0, the adversary can keep all three budgets nonnegative and reduce s by at most 1: reduce the queried support alone if it has positive budget; otherwise both others are positive and can be reduced together. Queries to the excluded first coordinate can be answered truthfully without reducing a budget. Therefore 2e queries after the first do not suffice. The same argument supplies a lower bound N+2e−2 by answering 0 for the first N−3 probes and then choosing three untouched coordinates, for N≥3.

## Fixed queries, for comparison

**Nonadaptive optimum for N≥3: (N−1)e+N−2.** Sort query multiplicities w₁≤w₂≤…≤w_N (here w denotes a count). The triangle of weight-two supports on the first three coordinates has Hamming diameter w₂+w₃ in response-string space. Three binary strings have a common radius-e Hamming ball iff their pairwise distances are ≤2e: coordinatewise majority gives three disjoint minority-position sets, and if one mismatch count exceeds e, flip exactly its excess from that set. Thus the schedule needs w₂+w₃≥2e+1; w₃≥e+1 follows, and their sum plus the other N−3 larger counts gives the bound.

Use multiplicities (0,e,e+1,…,e+1) for the construction. For e≥1, two feasible words cannot differ on two queried coordinates, since their response strings would have distance ≥2e+1. Their projections therefore have diameter ≤1 and contain at most two patterns. Parity fixes the omitted bit. The at most two feasible supports differ at no more than two coordinates, so two nonempty even supports cannot be disjoint; report a common coordinate. At e=0 two coordinates are unqueried; report any observed 1, or if there is none, both unqueried coordinates must be 1.

Run `node audit.mjs` to enumerate reachable score vectors for the greedy strategy at N=4..8, e=0..8. The code checks the certificate condition for all reply paths, not just stochastic samples. It is not the proof and no novelty claim is attached.
