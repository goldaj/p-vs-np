# Exact fixed-matrix maxima at ranks 15, 17 and 18

For rank r over F₂, row and column weights at most three, and no all-one 2 by 2 submatrix, the maximum numbers of ones are **75, 87 and 93** at ranks 15, 17 and 18. [Rank 16](RANK_SIXTEEN_EXACT.md) has maximum 84. Each lower witness is a direct sum: rank 14 plus a 3-star, rank 16 plus a 3-star, and rank 14 plus a Fano block, respectively.

For each proposed larger case, there are no leaves (a leaf pivot would contradict the preceding rank maximum), and any two weight-two row supports are disjoint (otherwise deleting their at most three columns leaves more ones than the rank r−2 maximum). Basis budget and singleton count then give the sharpened inequality of the [two-unit slack lemma](TWO_UNIT_PRIVATE_SLACK.md). Rank additivity and the smaller-rank maxima show that all larger cases are connected: the largest disconnected upper bounds at ranks 15, 17 and 18 are 75, 87 and 93, respectively. E is the number of ones and p the number of singleton column labels.

## Rank 15

[The E78 proof](RANK_FIFTEEN_UPPER_77.md) leaves only 26 by 26 candidates with E76 or E77. Put d=78−E. Include all d weight-two rows in a row basis, so B=45−d and p≥7+d. The unsharpened bound p≤12 already gives q≥3. The slack lemma applies directly when q≥4; when p=12,q=3 the slack is exactly zero and its zero-slack argument needs only that there is a saturated vertex, so still excludes the case. Thus p≤10 (for the p=11 case q=4).

The [near-cubic replay](rank15_near_cubic75.cpp) enumerates allowed bases including required row deficiencies, triple support classes, and zero to d exceptional private–private pairs. Each exceptional pair column must remain at degree two. For every basis it checks all individually legal cubic extra rows, using at most three selected private vertices and forcing their nonprivate high neighbors to occur in the coefficient support. This excludes every remaining case; eleven extra rows are required.

| E | p | Rank-15 supports | Max individually legal extra triples |
|---:|---:|---:|---:|
| 77 | 8 | 97,754 | 6 |
| 77 | 9 | 330,444 | 8 |
| 77 | 10 | 424,538 | 9 |
| 76 | 9 | 283,948 | 8 |
| 76 | 10 | 632,306 | 9 |

The 1,768,990 supports completed exactly. Compile with `g++ -O3 -std=c++17 rank15_near_cubic75.cpp -o check`; run each row as `./check p d`.

## Rank 17

Charging gives at most 90. For E≥88 both shores have ≥30 vertices. The unsharpened inequality 6a+2b≤9r+E already excludes a≥31 or b≥31. Thus 30 by 30. Put d=90−E, B=51−d. Then p≥9+d and p≤12, so q≥5 and the slack lemma implies p≤10. This excludes E88 and leaves E90 at p=9,10 and E89 at p=10. The [cubic replay](rank17_cubic87.cpp) gives 5,924 and 2,298 bases with at most three and four legal extra triples, respectively. The [near-cubic replay](rank17_near_cubic87.cpp) gives 197,512 bases with at most five. Thirteen were required. Use identical compilation; cubic takes p, near-cubic takes p and d.

## Rank 18

Charging gives at most 95. At E≥94 both shores have ≥32 vertices, while the unsharpened dimension inequality already excludes a≥33 or b≥33. Thus 32 by 32. Put d=96−E, B=54−d. Then p≥10+d and p≤12; q≥6, so the slack lemma improves the upper bound to p≤10. Both 94 and 95 are impossible, proving 93 without enumeration.

These are restricted matrix theorems with constructive lower witnesses and exact finite computations as stated. They are not Lean theorems, general circuit lower bounds, or OpenGoat submissions.
