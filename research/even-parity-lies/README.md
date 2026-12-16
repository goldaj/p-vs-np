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


## Two verified Lean helpers

[EvenParityLies.lean](EvenParityLies.lean) formalizes preservation of the one-unit top score gap under updating a minimum, and the final four-score arithmetic certificate. It does not formalize the remaining strategy, information model, or adversary. The direct transcript certification algorithm is valid without a greedy history: discard the tested index, sort the remaining scores, and minimize sums over even nonempty prefixes. For a fixed size the sorted prefix is cheapest. A minimum-score index is the best index to test, since in any support avoiding it an exchange for that minimum can only lower cost when constructing a support avoiding a competitor.

### Exact adaptive cases for one and two lies

For one lie, to rule out N−1 probes answer 1 first at x and then 0, unless every coordinate through the final probe is distinct, in which case answer 1 last. With no repeated query, the first and last queried cells and the unique unqueried one form a feasible triangle of two-cell supports. With one repeat, take x and two untouched cells; even a repeated query of x adds only one zero at x. With two or more repeats, three untouched cells suffice. Thus the exact cost is N.

For two lies, a 2N−3-query all-zero path can succeed only with sorted counts (0,1,2,...,2); otherwise two least counts excluding the minimum have sum at most two and the three least cells form a feasible triangle. If its final probe is on a count-two cell, change just that answer to 1. The three least scores are then 0,0,1 with one reported 1, so a triangle survives. If the last probe is on the count-one cell, its preceding probe is on a count-two cell. Change that preceding answer to 1, producing three zero scores and one reported 1. Answer 0 to whatever final query the altered strategy picks, retaining three scores with each pair sum at most one. This proves the matching lower bound 2N−2. These two lower bounds apply to N≥4 and are mathematical, not formalized in the file.

Compiled with `og lean EvenParityLies.lean --hub pnp --warnings` against official offline judge image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` on 16 December 2026. SHA-256 of the checked source: `cd0720014f8fc6c02f5cdfc618ede4610605cacfcd24a45062aeb2a4d46f31d8`. No OpenGoat desk submission or verdict.
