# Block-diagonal edits at small residual rank

**Status:** written consequence of the [multi-border inverse lemma](CAUCHY_MULTI_BORDER_INVERSE.md), not a new official submission or formal verification.

Let B be a diagonally scaled Cauchy q-by-q matrix, and let E be invertible and block diagonal after the same row/column block partitions used for B (independent permutations of row and column labels are allowed). Suppose rank(B+E^-1)≤s with q≥3s+1. If s=0 all entries of E must form one dense block. More generally, some block has size at least q−s. If that block has size exactly q−s, it has at least (q−s)(q−2s) nonzero entries in E.

**Block concentration.** Write S=B+E^-1. For a union of whole blocks with p rows, the complement's columns contribute a p-by-(q−p) submatrix S equal to B. It has rank min(p,q−p) by nonzero Cauchy minors, so there is no union of size in [s+1,q−s−1]. If there is no block of size at least q−s, all blocks have size at most s. For s>0, adding these blocks until the union first exceeds s gives size at most 2s≤q−s−1, a contradiction. When s=0, any nontrivial partition makes a nonzero off-block Cauchy entry in S, impossible. The dense inverse of a Cauchy matrix follows from its cofactor formula.

**Density at the boundary.** If the small complement has size s, partition S into big and small blocks S11,U,V,S22. The off-diagonal Cauchy borders U,V each have rank s, so S has rank exactly s. In a rank-s factorization S=P Q, the columns of Q on the small complement must be independent (because U has full column rank), and the rows of P on that complement must be independent (because V has full row rank). Therefore S22 is invertible and S11=U S22^-1 V. The large edit block satisfies

    E11 = -(B11 - U S22^-1 V)^-1.

By the inverse sparsity bound for s true Cauchy borders, each row has at most s zeros. This yields the stated support floor, even before counting small blocks. If the complement has fewer than s positions, the rank factorization does not force the same equality; no analogous boundary density is asserted here. The statement concerns the square invertible compressed-edit setup; it does not license a conclusion for singular edit blocks or general rank-r approximation.
