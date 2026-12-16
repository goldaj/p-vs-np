# Sharp edge maxima at crossing ranks two, three and four

For a C4-free bipartite graph of maximum degree three, its number of edges at biadjacency-matrix rank 2, 3 or 4 over F₂ is at most **6, 12, 21**, respectively, with equality at each rank. Rank 2 also has a [short analytic proof](SMALL_CROSSING_RANK.md). The upper bounds at ranks 3 and 4 here use exact finite enumeration, independent of vertex count, not a Lean theorem.

## Finite reduction without limiting graph size

Discard isolated rows and columns. A rank-r binary matrix admits a rank factorization: rows and columns have labels in F₂^r, and adjacency is their binary dot product. Both label sets span F₂^r; all labels are nonzero. An invertible change of basis on the row labels and its inverse transpose on the column labels puts a basis of row labels at the standard e_i. We enumerate the optional remaining row labels and column subsets, first with each type used once. Reject any degree above three, any pair of row vertices sharing two neighbors, and any column-label set failing to span.

The original matrix can repeat labels, but a repeated type must be a leaf: duplicating a vertex with two neighbors creates a C4. In a component other than an isolated edge, leaf copies can fill degree up to three at each adjacent neighbor independently. For an isolated edge, one side can be tripled but both cannot be duplicated. Therefore for a fixed base support the exact maximum is its edge count plus 3−degree for every degree-at-least-two vertex with an incident leaf, and plus two for each isolated edge. These operations preserve rank and C4-freeness and achieve the computed maximum.

`node check_small_rank_maxima.js` enumerates 2, 16, and 2,048 fixed-basis row-label pools and 8, 208, and 9,164 valid complete type supports respectively. Computed maxima: 6, 12 and 21. As an independent cross-check at rank 3, direct enumeration of type multiplicities (including both sides' repetitions) also yields 12.

Sharp examples are two disjoint 3-stars at rank 2, the vertex–edge incidence matrix of K4 at rank 3, and the Fano incidence graph at rank 4. In the latter, use rows and columns indexed by nonzero vectors in F₂³ and entries 1+a·x; row and column degree are 3, any two rows meet once, and the row span is the four-dimensional affine-linear evaluation space. These examples verify attainability analytically. The result is not a general varying-cut circuit lower bound or an OpenGoat submission.
