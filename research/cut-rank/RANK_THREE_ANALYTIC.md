# Exact rank-three bound: 12 ones

Let M be a binary matrix of rank exactly three over the two-element field. Suppose each row and column has at most three ones and no two rows have ones in the same two columns. Then M has at most **12 ones**, and this is sharp.

Remove zero rows and columns. A rank factorization writes entries as dot products of row types and column types in the three-dimensional vector space over the two-element field. Let A and B be the sets of distinct nonzero row and column types. A repeated row type contributes at most three ones in total: its row cannot contain two ones (two copies would make a forbidden rectangle), and the unique nonzero column has degree at most three. A type that occurs once also contributes at most three. The same holds for columns. It therefore suffices to show that at least one shore has at most four types.

Suppose both shores have at least five types. There are at most two nonzero column types missing from B. Each pair of distinct rows has precisely two common neighbors in the full seven-column dot-product universe: the two independent linear equations requiring both dot products to equal one have two solutions, neither zero. At least one of these neighbors must be missing from B, or the two rows form a forbidden rectangle. Thus every pair in A must lie together in the neighborhood of one of at most two missing types. Each neighborhood has size at most four and is a proper subset of A. Two proper subsets cannot cover all pairs: take one vertex outside each; if they coincide, pair the common vertex with any other vertex. The resulting pair belongs to neither subset. This contradiction proves the bound.

A sharp witness (rows 2,3,4,5 and columns 1,2,3,4,5,7 in bit-vector coordinates):
```text
011001
110010
000111
101100
```
The four rows have weight three, pairwise intersections all have size one, and the six columns have weight two. The first three rows are independent, and the fourth is their sum, so the binary rank is three.

Written finite-dimensional proof; not an end-to-end Lean result, not submitted to OpenGoat, and not a circuit separation.
