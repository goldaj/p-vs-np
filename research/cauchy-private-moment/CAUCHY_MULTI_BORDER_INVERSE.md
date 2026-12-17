# Multi-border Cauchy corrections: an inverse row has at most r zeros

**Status:** written algebraic supplement, not yet formalized in Lean, and not an OpenGoat submission.

Partition a Cauchy matrix on two disjoint sets of row poles and column poles as a square m-by-m main block A, its r-column and r-row borders U,V, and the r-by-r corner C. Distinct poles are required on each shore, and all relevant sums must be nonzero. Allow an arbitrary r-by-r matrix G over the same field. If T=A-U G V is invertible, then every row and column of T inverse has at most r zeros. The statement also holds for nonsingular row and column diagonal scalings of the original Cauchy array, by absorbing border scalings into G.

Fix a deleted main row, leaving row set I, and vary the deleted main column with pole y, leaving column set J. Put D=A[I,J], which is invertible (an empty matrix is understood if m=1). Let X_s and Y_t be the auxiliary row and column poles. The cofactor of T, up to a nonzero factor and a fixed sign, is

    det(I_r - G V[:,J] D^-1 U[I,:]).

For each (s,t), append precisely that one row and column to D. The Cauchy determinant identity and the Schur complement give the corresponding entry of the small Schur complement:

    (C - V[:,J] D^-1 U[I,:])_st
       = C_st * L_s * R_t * (X_s + y)/(Y_t - y),

where

    L_s = prod_{i in I}(X_s-x_i) / prod_{j in all main columns}(X_s+y_j),
    R_t = prod_{j in all main columns}(Y_t-y_j) / prod_{i in I}(x_i+Y_t).

Here L and R do not depend on the deleted column. Since

    C_st * (X_s + y)/(Y_t - y) = 1/(Y_t-y) - C_st,

the small Schur complement, as a function of y, is a constant matrix plus a rank-one term L times the row (R_t/(Y_t-y))_t. Consequently the cofactor factor determinant is the determinant of a constant matrix plus a rank-one update with this same varying row; by multilinearity it is a constant plus a fixed linear combination of (Y_t-y)^-1. Equivalently, multiply by prod_t(Y_t-y) to get a polynomial of degree at most r, with a nonvanishing denominator at every main column pole. This polynomial cannot be identically zero: for a fixed deleted row, the full cofactor list cannot vanish for an invertible matrix. The distinct main column poles therefore give at most r zero cofactors. Transpose, swapping row/column poles and G with its transpose, to obtain the other direction.

This contains the [one-border observation](CAUCHY_ONE_BORDER_INVERSE.md) and can replace support casework **only when the low-rank correction lies in actual Cauchy row and column border spaces**. It is not a bound for an arbitrary rank-r update, and it gives no new claim on the OpenGoat intermediate-rank task.

## Sharpness when m=r+1 over an infinite field

One can force exactly r zeros in an inverse row, even with a rank-one G allowed to use the whole border space. Fix main row i and a main column j and set J to the other r main columns. The square Cauchy matrix V[:,J] is invertible, so choose the row vector g satisfying g V[:,J]=A[i,J]. The scalar tau=A[i,j]-g V[:,j] is nonzero: otherwise the r auxiliary rows and row i restricted to all m main columns would be linearly dependent, contradicting their square Cauchy determinant.

Choose a column p with U[i,:] p=1 and (A^-1 U)[j,:] p nonzero. The latter row is nonzero because, by Cramer's rule, each entry is the ratio of two nonzero Cauchy determinants with a single column replacement. The affine hyperplane U[i,:] p=1 spans the vector space, so a nonzero row functional cannot vanish on it. Put G=p g. Row i of T is exactly tau times the coordinate row e_j^T, and the rank-one determinant lemma gives

    det(T)/det(A) = 1-g V A^-1 U p = tau (A^-1 U)[j,:] p,

which is nonzero. Row j of T inverse is therefore tau^-1 e_i^T, with m-1=r zero entries. Thus the dependence on the number of available border columns/rows cannot in general be replaced by the rank of the chosen correction G.
