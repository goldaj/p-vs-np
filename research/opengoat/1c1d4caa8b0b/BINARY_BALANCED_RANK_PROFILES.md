# Exact balanced rank profiles of four binary positions

Over the two-element field the sorted ranks of the three balanced 4×4 flattenings are exactly

`000, 111, 122, 144, 222, 233, 244, 333, 344.`

Every other field admits these nine profiles and also 444. This small rank-profile classification is a separate GitHub calculation, not an additional venue submission or a Lean certificate.

* A zero rank means zero tensor. A rank-one cut factors into two 2×2 matrices, and both other ranks equal the product of those two ranks (1, 2 or 4 for nonzero factors).
* If one cut has rank two, decompose there as a sum of two terms: A0⊗B0 + A1⊗B1 in its tensor product notation, with independent 2×2 matrices on each side. Base-change to an algebraic closure, preserving all ranks. If either two-dimensional pencil consists solely of singular matrices, write its basis matrices as uv^T and xy^T. If both pairs of vectors were independent, their sum would be invertible. Hence the pencil has a common row or column factor. The tensor consequently has a common vector factor on one position, making all balanced ranks at most two.
* Otherwise choose an invertible first matrix A_w from the A pencil and an invertible first dual matrix B_l with l(w)=1. The latter is possible because the homogeneous nonzero determinant polynomial of the B pencil cannot vanish on that whole affine line (its nonzero scalar multiples cover an open set). Complete the A basis with a vector in ker(l). Independent changes of basis on the four individual positions now make the first A and B matrices identities. In the other two flattenings the matrices, up to permutations, are I⊗I+A⊗B and I⊗I+A⊗B^T. They have the same rank because every square matrix over a field is similar to its transpose. Thus a rank-two cut implies either all ranks are at most two, or the remaining ranks are equal.
* The [signed determinant relation](https://arxiv.org/abs/quant-ph/0212069) (Luque–Thibon, equation (10), with the corresponding orientation signs) excludes exactly one rank-four cut over every field. It also excludes all three ranks four over GF(2), where every nonzero determinant is one. The [field-boundary note](SIMULTANEOUS_FIELD_BOUNDARY.md) gives all-three-full witnesses over the other fields.

The nine allowed masks, with coefficients in {0,1} indexed little-endian across four binary positions, are 0x0, 0x1, 0x6, 0x660, 0x16, 0x118, 0x661, 0x12c, 0x672 respectively. Exact integer minor calculations found a determinant ±1 minor for each indicated maximal rank and confirmed all larger minors vanish as integers. Thus all nine witnesses retain their ranks over every field. Exhaustive GF(2) counts in the same order are 1, 81, 324, 108, 2922, 7776, 4860, 24192, 25272, summing to 65,536.

In particular the exact maximum weighted sum over the three cuts over GF(2) is 4 times the sum of nonnegative weights minus the least weight. The 344 witness permits any placement of the sole deficit by coordinate relabeling. This is a fixed four-position statement and not a tensor-power multiplication theorem.
