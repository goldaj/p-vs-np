# Exact fixed-matrix maxima at ranks 12, 13 and 14

For binary matrices of rank r over F₂, with row and column weights at most three and no all-one 2 by 2 submatrix, the maximum numbers of ones are **63, 66, 72** at ranks 12, 13, 14 respectively. These extend [the rank-eleven result](RANK_ELEVEN_EXACT.md). They are not claims about general circuits, Lean theorems, or submissions to OpenGoat.

## Rank 12: 63

The [charging bound](https://github.com/goldaj/p-vs-np/commit/44adb0bef18925c4a7b91af7bb4b18e8e021d0cf) gives floor(117·12/22)=63. The direct sum of three C4-free [rank-four Fano blocks](RANK_EIGHT_EXACT.md), 21 ones each, attains the bound.

## Rank 13: 66

Add a disjoint rank-one 3-star to the rank-twelve witness. For a counterexample E≥67, there can be no leaves: a leaf pivot removes at most three ones and one rank, leaving at least 64 ones at rank at most 12. There can be at most one weight-two row on either shore. Indeed two such rows are distinct and independent; deleting their support union of at most four columns leaves at least 55 ones at rank at most 11, exceeding 54. The charging bound gives E≤69. The degree sum rules out 67, which is 1 mod 3; E=68 requires exactly 23 rows and columns, one defect per shore, and E=69 is cubic 23 by 23.

Include the single deficient row in an E68 row basis. With p singleton labels, total basis weight 38 gives h=p−8 triple labels and a=31−2p pair labels. At most one private–private pair is possible, because such a pair must actually have full column weight two. Thus a−1≤3(13−p), giving p=8 or 9. At E69 the basis weight is 39, h=p−7, a=30−2p and no private–private pair; this gives p=7..9.

Use the same [exact enumeration method](RANK_ELEVEN_EXACT.md) to choose canonical triples, any deficient row and exceptional pair, then complete pair labels under the row budgets and no-rectangle constraints. At least ten cubic nonbasis rows of distinct supports are necessary. The [Node enumerator](rank13_near_cubic66.mjs) finds:

| Ones | Private labels | Full-rank supports | Maximum individually legal nonbasis rows |
|---:|---:|---:|---:|
| 69 | 7 | 16,290 | 3 |
| 69 | 8 | 3,778 | 4 |
| 69 | 9 | 666 | 7 |
| 68 | 8 | 10,162 | 4 |
| 68 | 9 | 1,906 | 6 |

The 32,802 supports finish the two remaining cases.

## Rank 14: 72

The rank-ten witness with 51 ones plus one rank-four Fano block gives 72. At E≥73 there can be no leaves (rank 13 has maximum 66); any two weight-two rows have disjoint support, since otherwise deleting their union loses at most nine ones and leaves at least 64 at rank at most 12, exceeding 63. Charging gives E≤74.

For a shore of size a and opposite size b, include all d=3a−E weight-two rows in the basis (disjoint supports imply independence; d>14 is impossible). The basis weight is B=42−d. Then p≥2b−B, there are 3b−B−2p pair labels, and at most 3b−E of them can be private–private. The other pair labels use at most 3(14−p) nonprivate capacity, implying p≤42+B−E. Both shores have at least 25 vertices. If a≥26 (in either orientation), B is too small for these p bounds to coexist. Thus only 25 by 25 remains. E73 has B=40 and would require p≥10 but p≤9. E74 has B=41 and p=9, no triple labels, and precisely one private–private pair. The [enumerator](rank14_near_cubic72.mjs) processed 2,000 full-rank supports and found at most four individually legal additional rows (eleven are required). This excludes 74 and completes the result.
