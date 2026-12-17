# Counting private-singleton slack more sharply

Use the notation and hypotheses of [the two-unit lemma](TWO_UNIT_PRIVATE_SLACK.md): a connected, leaf-free, C4-free matrix of maximum degree three, excluding the Fano block. Let r=p+q be the rank of the chosen row basis, B its weight, E all ones, pmax=3r+B−E, and s=pmax−p.

Let a count high q–q pairs, d count low q–q pairs, b count nonprivate incidences in heavy labels and nonprivate basis deficiencies. Let k_p count low q–private pairs and k_s count deficient private singleton columns. A high means full degree three. The identity s=δ_b−e+L in the earlier lemma gives exactly
`s = a + 2d + b + k_p + k_s`.
Here low q–q pairs are counted once in L and once in δ_b−e. A heavy column cannot be deficient and e exhausts the deficient private–private pairs.

An unsaturated q vertex has at least one incident capacity defect. Counting all their endpoints gives q₀≤2a+2d+b+k_p. Recounting only protected endpoints improves this to g₁≤a+2d+b+k_p, because a high q–q pair cannot join two protected rows ([locality lemma](GENERAL_CROSSING_BOUND_153_29.md)). A saturated vertex with no two-high private neighbor would be isolated Fano. Good two-high neighbors cover at most g₁ saturated vertices (each good one has at most one saturated neighbor); bad ones have a deficient private singleton, counting at most two per such column. Thus q−q₀≤g₁+2k_s. This yields **q≤3s**.

The q incidence balance is x=3q−2a−2d−b−k_p. The total good-row incidence at unsaturated rows gives 2g−g₁≤2q₀, and t≤k_s. Combining with x≤p+g+t yields

`3q-p ≤ (9/2)a+5d+(5/2)b+(5/2)k_p+k_s ≤ (9/2)s.`

Substituting q=r−p and s=pmax−p gives **p≤9pmax−6r**. On shores A,B' with disjoint deficient row supports, take all deficient rows in the basis; its weight is B=3r−3A+E and p≥2B'−B. The new consequence is **30A+2B'≤51r+E**.

## Exact ranks 21 and 25

The component partition recurrence in [the rank-22 note](RANK_TWENTY_TWO_EXACT.md) bounds proper disconnected partitions by 108 at rank 21 and by 129 at rank 25 (using rank 21 = 108, rank 22 = 114, rank 23 ≤120 and rank 24 =126 for the latter). Each lower bound is the preceding rank's witness plus a three-edge star.

* Rank 21: the starting upper bound is 110. At E109 or E110 a leaf would leave more than 105 ones at rank at most 20, and overlapping degree-two supports would leave more than 99 at rank at most 19. Shores are at least 37. A shore of size at least 38 has pmax≤12 and p≥15, impossible even without the new lemma. At 37×37, pmax=15 and p≥12, against the new p≤9. The exact maximum is **108**.
* Rank 25: the starting upper bound is 131. At E130 or E131 no leaf (rank 24 ≤126) or overlap (rank 23 ≤120) is possible. Shores are at least 44. A shore of size at least 45 has pmax≤15 and p≥17. At 44×44, pmax=18 and p≥14, against the new p≤12. The exact maximum is **129**.

A separate immediate corollary of [the 1017/193 bound](GENERAL_CROSSING_BOUND_1017_193.md): for r=4k, 1≤k≤12, the upper bound is 21k+floor(15k/193)=21k, attained by k independent Fano blocks. In particular ranks 40, 44 and 48 have maxima **210, 231 and 252**.

These are restricted fixed-matrix statements. There is no OpenGoat submission or machine verification of the graph arguments.
