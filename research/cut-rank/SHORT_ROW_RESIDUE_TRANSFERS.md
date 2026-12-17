# Two rank-residue transfers from deleting a short row

Here E counts ones in a fixed subcubic C4-free binary matrix, and M(r) is its maximum at rank r. Deleting the columns of a nonzero row of weight at most two costs at most six ones and lowers rank by at least one (the projection kills that nonzero row). The same observation applies after transposition.

## The exact runner-up at multiples of four

If M(4k−1)≤21k−9, neither 21k−1 nor 21k−2 ones is possible at rank 4k. Each proposed count is not divisible by three, so there is a nonzero row of weight at most two. Deleting its columns leaves at least 21k−8 ones, contradicting the preceding cap. Here the smaller-rank cap also bounds ranks below 4k−1, since one can bring any lower-rank matrix up to that rank by adjoining disjoint one-entry blocks.

The [general maximum 21k](SHARP_SUBCUBIC_CROSSING_BOUND.md) is attained by k Fano blocks. Replacing one with the [18-incidence rank-four block](RANK_FOUR_NON_FANO.md) attains 21k−3, so that is the exact runner-up. The hypothesis holds for k=1,2,3 by the exact caps [12 at rank 3](RANK_THREE_ANALYTIC.md), [33 at rank 7](RANK_SEVEN_EXACT.md), and [54 at rank 11](RANK_ELEVEN_EXACT.md). In particular the runner-up at rank 12 is **60**, below 63.

## Coupling the two unresolved residues

If a rank 4k+2 matrix attains the putative upper endpoint 21k+10, then rank 4k+1 must attain 21k+4. Indeed the count again is not divisible by three, and deleting the support of a weight-at-most-two row leaves at least 21k+4. The [unit-deficit exclusion](UNIT_DEFICIT_EXCLUSION.md) bounds rank 4k+1 by 21k+4; the general cap at rank 4k is only 21k. Hence equality holds at rank 4k+1 and the deletion costs exactly six: the row has weight two and its two neighbor columns were cubic. This applies to every short row and column.

Therefore, if M(4k+1)=21k+3, then M(4k+2)=21k+9 for k≥1. For the lower bound take k−1 Fano blocks plus the [rank-six K5 triangle block](RANK_SIX_EXACT.md). This is a conditional implication, not a resolution of the open general rank-4k+1 gap.

Written elementary transfers, not Lean-formalized or submitted to OpenGoat.
