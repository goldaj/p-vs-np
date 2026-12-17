# Rank 22: exactly 114 ones

For a C4-free binary matrix of rank 22 with row and column weights at most three, the maximum number of ones is **114**. The rank-18 extremizer (93 ones) plus a rank-four Fano block (21) gives the lower bound. The [1017/193 bound](GENERAL_CROSSING_BOUND_1017_193.md) gives at most 115.

Suppose there are 115 ones. Remove zero rows and columns. A leaf could be removed with its opposite vertex, losing at most three ones and decreasing rank by at least one, in contradiction with the rank-at-most-21 upper bound 110. If two degree-two rows on the same shore have overlapping supports, delete their union of three columns; the two distinct rows are independent, and their removal from the restricted row space loses at least two dimensions. At most nine ones are lost, leaving at least 106, above the rank-at-most-20 bound 105. The same holds after transposition.

Hence the degree-two rows on either shore have disjoint supports and can all be extended to a row basis. Let a,b be the shore dimensions, each at least 39. The basis has weight B=66−3a+115 and its private-column count p satisfies 2b−B≤p≤66+B−115. If a≥40, then B≤61 and p≥17 but p≤12. The transpose yields the same for b; thus a=b=39.

At 39×39, B=64 and 14≤p≤15, so q=22−p≥7. The graph must be connected: the upper bounds for component ranks 1–21 are
`3,6,12,21,24,30,33,42,45,51,54,63,66,72,75,84,87,93,99,105,110`.
Maximizing their sum over partitions of 22 into at least two positive parts gives 114; this follows by the recurrence D(0)=0, D(i)=max(D(i−j)+u(j)) over 1≤j≤min(i,21). Rank and weight are additive across components. A rank-22 connected graph cannot be the Fano block. Apply [the two-unit private slack lemma](TWO_UNIT_PRIVATE_SLACK.md): p≤66+64−115−2=13, a contradiction.

This is a fixed-matrix extremal result, not a circuit separation. The arithmetic implication for the universal bound is checked in Lean; this rank argument is written mathematics, not an OpenGoat submission.
