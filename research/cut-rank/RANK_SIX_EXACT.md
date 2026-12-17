# Rank six: sharp maximum of 30 incidences

A subcubic C4-free binary matrix of rank exactly six has at most **30 ones**. The bound is attained by taking the ten triangles of the complete graph K5 as rows and its ten edges as columns.

**Upper bound.** The [sharp general bound](SHARP_SUBCUBIC_CROSSING_BOUND.md) leaves only 31 as a possible larger value. If E=31, each nonzero shore has at least 11 vertices by the degree-three cap. The [strong dimension inequality](CLEAN_EDGE_SLACK_AND_ODD_RANKS.md) gives 198A+10B≤339r+5E, but the left-hand side is at least 2288 and the right-hand side is 2189, a contradiction.

**Construction.** A row has three edges and every edge is in three triangles. Two distinct triangles cannot share two edges, so no 2-by-2 all-ones submatrix occurs. Fix a root vertex. The six triangles containing the root are linearly independent over GF(2), since each has its own non-root edge. These six triangles span every triangle edge-vector: add root triangles to cancel all its non-root edges. The remainder is an even-degree edge set supported on a star, hence zero. Thus the rank is six and E=30, with deficit 21·6−4·30=6.

An independent direct computational check enumerated a binary row span of 64 vectors for a 10-by-10 cubic witness with 30 distinct within-row column pairs. The argument above needs no exhaustive search. It is not a Lean theorem, an OpenGoat submission, or a circuit separation.
