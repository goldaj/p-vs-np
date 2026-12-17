# Rank sixteen: exact maximum 84

For rank-sixteen binary matrices over F₂ with all row and column weights at most three and no all-one 2 by 2 submatrix, the maximum number of ones is **84**. Take four disjoint Fano blocks (rank four and 21 ones each) for the lower bound.

The [charging bound](https://github.com/goldaj/p-vs-np/commit/44adb0bef18925c4a7b91af7bb4b18e8e021d0cf) gives at most floor(117·16/22)=85. At 85 ones there can be no leaves: a leaf pivot removes at most three ones and one rank, leaving at least 82 ones, above the charging bound of 79 at rank at most 15. Remove isolated rows and columns. If two weight-two rows exist, their vectors are independent (equal supports would make a forbidden rectangle). Delete their union of at most four columns. This drops the rank by at least two and leaves at least 73 ones, contradicting [the rank-fourteen maximum of 72](RANK_TWELVE_TO_FOURTEEN_EXACT.md). Thus any counterexample has at most one weight-two row, all others cubic. But a sum of degrees all three except possibly one two is never 85 (which is 1 mod 3). The upper bound follows.

This does not require the exact rank-fifteen maximum. It is a fixed-matrix analytic consequence, not a general circuit statement, Lean theorem or submission to OpenGoat.
