# Exact rank 4k+2 through 202

For C4-free subcubic binary matrices of rank 4k+2 with 1<=k<=50, the exact maximum number of ones is **21k+9**. This written conditional chain uses the established fixed-matrix inequalities linked below; it is not an end-to-end Lean theorem, an unrestricted circuit bound, or an OpenGoat submission.

The [sharp ratio 21/4](SHARP_SUBCUBIC_CROSSING_BOUND.md) leaves only E=21k+10 to rule out. A leaf would allow removal of at most three ones at a rank loss of one, leaving at least 21k+7 ones at rank at most 4k+1, in contradiction to the [deficit-one exclusion](UNIT_DEFICIT_EXCLUSION.md) and the sharp ratio (together these allow at most 21k+4 there).

Since 21k+10 is 1 mod 3 and there are no leaves, some nonzero row has weight two. Both incident columns must have degree three: otherwise deleting the two columns removes at most five ones and drops rank at least one, leaving too many for rank at most 4k+1. Delete both cubic columns. Exactly one nonzero row disappears: this designated row does, and any other disappearing row would have the same weight-two support, yielding a 4-cycle. Thus the remainder has E'=21k+4 and rank r'=4k+1 (the smaller-rank sharp ratio would otherwise allow at most 21k). Its deficit 21r'−4E' equals five.

The remainder has no leaf (such a pivot forces deficit at least nine). It has no intersecting distinct weight-two row supports or column supports either: deleting the union of two overlapping size-two supports removes at most nine ones and drops rank at least two by independence of the supports, forcing deficit at least six. Apply the [strong dimension inequality](CLEAN_EDGE_SLACK_AND_ODD_RANKS.md) to each connected non-Fano component in one fixed orientation. It also holds numerically on a Fano component (A=B=7,r=4,E=21 gives 1456<=1461). Removing zero rows/columns and summing is valid by additivity of incidence count and rank across components. Consequently 198A'+10B'<=339r'+5E' for the residual row and column counts A',B'.

Before the deletion, both shores had at least ceil((21k+10)/3)=7k+4 vertices. The residual row shore loses exactly one, the column shore exactly two. Therefore
[
  198(7k+3)+10(7k+2)
  =1456k+614
  le 339(4k+1)+5(21k+4)
  =1461k+359,
]
forcing k>=51. This rules out the larger value throughout the stated range even for disconnected matrices.

For attainment take (k−1) Fano incidence blocks and the [rank-six K5 triangle incidence block](RANK_SIX_EXACT.md) with 30 ones; their disjoint sum has rank 4(k−1)+6 and 21(k−1)+30 ones. The argument does not address k>=51 or other residues.
