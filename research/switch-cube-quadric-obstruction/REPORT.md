# A finite-field degree obstruction for switch-cube separators

For a fixed field F_q, suppose a piece is an intersection of polynomial zero sets with total defining degree D. If it is nonempty and lies entirely in the nonzero-block-sum target on m blocks, then **m ≤ (q−1)D**. Thus r quadratic equations over F_3 cannot form even one nonempty valid piece when m>4r. In particular two or three quadrics fail beyond 8 or 12 blocks, respectively; this is nonexistence of an exact cover of this type, not a finite exponential estimate. A single degree-d hypersurface over F_q has the analogous threshold m>(q−1)d. The claim is about actual polynomial zero sets, not arbitrary line-closed sets.

## Proof

Choose any point of the piece, and freeze all but one coordinate of each block at the chosen point. The remaining free coordinates, shifted by fixed constants, are the m block sums. The slice of the piece is nonempty and confined to the torus (F_q^*)^m. After affine substitution, let its defining polynomials be f_1,…,f_r. The polynomial P=product_i(1−f_i^(q−1)) evaluates to the indicator of their common zero set and has total degree at most (q−1)D. Reduce each exponent via x_j^q=x_j, preserving the represented function and never increasing total degree. The reduced polynomial is nonzero and has degree at most q−1 in each variable.

For each j, substituting x_j=0 yields the zero function on all remaining points, since the nonempty set is confined to the torus. By uniqueness of bounded-degree interpolation on a Cartesian finite-field grid, the resulting polynomial is identically zero. Hence x_j divides the reduced polynomial for every j. Every surviving monomial contains all m variables and has degree at least m, proving the bound.

A filter expressed as a conjunction of restrictions on at most k coordinates is vacuous **if every restriction contains the projection of the entire nonzero-block-sum target** and each block has k+1 coordinate positions: any assignment of k coordinates leaves an unused slot in every block, allowing completion to nonzero sums. The proof does not cover filters tied only to a piece or to unqualified auxiliary variables. It also gives no converse for m below the threshold.

Related [OpenGoat question](https://opengoat.com/c/pnp/t/c2c0c13e67e6). The desk returned waits-for-owner because the question already has findings awaiting disposition, so this independent argument was not posted or reserved there. It is an algebraic proof in this repository, not a Lean or platform verdict.
