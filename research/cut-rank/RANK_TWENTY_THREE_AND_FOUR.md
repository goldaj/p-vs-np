# Ranks 23 and 24 for the fixed crossing matrix

The [universal 1017/193 bound](GENERAL_CROSSING_BOUND_1017_193.md) gives **rank 24 exactly 126 ones**: its integer upper bound is 126 and six disjoint rank-four Fano blocks attain it. It also gives initial upper bound 121 at rank 23, sharpened here to **117–120**; exact rank 23 remains open.

The lower rank-23 bound is [the rank-22 witness](RANK_TWENTY_TWO_EXACT.md) plus a three-edge star. At E=121, or at E=120, no leaf is possible, because removal with its opposite vertex would leave more than 114 ones at rank at most 22. Two overlapping degree-two supports on one shore are impossible: deleting their union costs at most nine ones and drops rank by at least two, exceeding the rank-21 upper bound 110. Thus choose a basis including all degree-two rows. For shore sizes a,b its weight is B=69−3a+E; the private count obeys 2b−B≤p≤69+B−E.

* At E=121 both shores are at least 41, B≤67, and 15≤p≤15. Then q=23−p≥8 and the [two-unit slack inequality](TWO_UNIT_PRIVATE_SLACK.md) excludes a connected graph. Disconnected components cannot exceed 120: with the rank 1–22 bounds used for [rank 22](RANK_TWENTY_TWO_EXACT.md) and its new rank-22 value 114, the same partition recurrence has maximum 120 at the split 19+4.
* At E=120 a connected graph can only have a=b=40: a≥41 forces B≤66 and p≥14 but slack gives p≤13 (apply also after transposition). Cubic 40×40 leaves 11≤p≤16; this case is not ruled out. A disconnected E=120 would require an exact rank-19 weight-99 witness plus Fano, not currently established.
* At rank 24 and E=126 the same leaf and overlap exclusions use the rank-23 bound 120 and rank-22 maximum 114. If one shore has at least 43 vertices, B≤69 and p≥15, while p≤15 before applying slack. Hence a connected equality case would have to be cubic 42×42, with 12≤p≤16. The extremal value is established, not the connected classification.

All statements are restricted to C4-free, subcubic binary matrices. The new structural arguments are not formalized in Lean and were not submitted to OpenGoat.
