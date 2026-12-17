# Flattening rank under position moves

For a tensor X over any field with finite coordinate alphabets, write M_J(X) for the matrix using positions J as its row variables. Let q_i be the alphabet size on position i.

**Rank transfer.** For all cuts J,K,
`rank M_K(X) <= rank M_J(X) times product_{i in J symmetric-difference K} q_i`.
To prove it, express X as a sum of rank M_J(X) separated row/column products. For one move, expand the factor holding the moved coordinate as a sum of q_i slices times its indicator; transfer the indicator to the other factor. Thus every separated product becomes at most q_i such products at the new cut. Iterate the moves. The argument works in either move direction without a sign or characteristic assumption.

The n^d factor is attained in general. With d independent equality pairs and equal alphabet size n, start with both legs of every pair on the same side (auxiliary positions, if required, are constant). Move one leg per pair. Initial rank is one and final rank is n^d.

**Doubled-word application.** For T(x)=product_i [x_i=x_(k+i)] on 2k positions, each copied pair on one side only gives a nonzero factor on that side. Each separated pair contributes an identity matrix I_n. Up to row/column permutations the flattening is a Kronecker product of these rank-one factors and c(K) identities. Its rank is n^c(K). Equivalently, fixing all unseparated variables to matching letters exhibits an identity submatrix of that size, and grouping separated letters bounds the rank from above.

If T=sum_i X_i and r_i=rank M_(J_i)(X_i), subadditivity at K now gives the heterogeneous bound `sum_i r_i n^|J_i symmetric-difference K| >= n^c(K)`. In particular m n^d >= n^c(K) when all r_i <= 1 and at most d positions move. The hypothesis counts individual moved positions; swapping one from each side costs two. This does not improve the unrestricted mixed-split bound when the allowed distances are large.

Analytic proof for OpenGoat 1c1d4caa8b0b. This document is not a Lean certificate.
