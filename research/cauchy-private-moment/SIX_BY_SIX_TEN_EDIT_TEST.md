# A finite test for ten edits in a 6-by-6 rank-two Cauchy approximation

**Result.** For generic legal rational poles in the algebraic sense, at least eleven edits are required. The preceding [universal ten-edit floor](HIGH_CORANK_TWO_D_PLUS_TWO.md) does not assume genericity. For exceptional poles the following test is necessary and sufficient for attaining ten, after a finite number of row and column relabelings. We do not decide whether some exceptional rational pole configuration passes. This is a written analysis, not a Lean theorem or submission.

## Unique ten-edit support pattern

A rank-two approximation cannot agree on a full 3-by-3 submatrix. If an agreement row were full, the other five rows would have total degree at least 20 for 26 agreements overall, with pairwise intersection at most two. Counting pairs of these rows through six columns gives at most 20, while spreading 20 incidences over six columns minimizes that pair count at 24. Thus row degrees are at most five. Three rows of degree five would agree on at least three common columns, so at most two such rows exist. Reaching 26 agreements now forces degrees (5,5,4,4,4,4), on each shore.

The two singly edited rows have their edited cells in different columns: otherwise they and any twice-edited row miss at most three columns in total. Similarly no twice-edited row can have an edited cell in either of those columns, since it and the two singly edited rows would again miss at most three columns. Thus there are two isolated edits. The residual edit pattern is a 2-regular 4-by-4 bipartite graph. Two rows sharing both edited columns are excluded by joining them to a singly edited row. Consequently the residual edit pattern is one eight-cycle; its complement within the 4-by-4 block is another eight-cycle. The explicit test can therefore use allowed agreements (i,i) and (i,(i+1) mod 4) for i=0,1,2,3 in that block.

## Exact check for a fixed order of the poles

Write the comparison matrix in blocks with the two isolated edits as the diagonal entries s,t of a bottom-right block D. The 4-by-2 and 2-by-4 off-diagonal blocks U,V are unchanged Cauchy blocks; both have rank two. The off-diagonal entries u,v of D are unchanged. In a rank-two comparison the column span of the last two columns is full, and the bottom portions of all columns span dimension two because V has rank two. Hence D is invertible. Conversely setting the top-left block to U D^{-1} V gives rank two. For a required agreement value k=A_ij, with (a,b) the corresponding row of U and (c,d) the column of V, the condition is
```
k w − b d s − a c t − k u v + a u d + b v c = 0,   w = s t.
```
Solve the eight linear equations in (w,s,t), then check w=s t and w≠u v. If there are multiple linear solutions, use that same polynomial condition on their affine solution space. This is an exact equivalence, not a dimension heuristic. The universal floor guarantees that any successful completion changes exactly ten rather than fewer positions.

## A modular certificate of generic failure

The eight homogeneous equations on (w,s,t,1) cannot admit a common solution if a 4-by-4 coefficient minor is nonsingular. Choose rational integer poles x=(1,3,7,10,19,23), y=(−2,−5,−9,−14,−21,−27) and A_ij=1/(x_i−y_j). All denominators are nonzero modulo 101. For exact cells (0,0), (0,1), (1,1), (1,2), the coefficient rows modulo 101 are
```
34 29 47 59
17 80 79 16
38 41 64 55
59 99 26 21
```
and their determinant is 17 modulo 101. Thus the rational determinant function in the poles is not identically zero for this support ordering. For every other ordering it is a permutation of this nonzero rational polynomial numerator. The union of their zero sets is a proper algebraic subset, since there are finitely many orderings and their nonzero numerators have nonzero product. Outside it, no ten-edit rank-two approximation exists. This usage of genericity does not imply a lower bound of eleven for every legal rational pole choice.
