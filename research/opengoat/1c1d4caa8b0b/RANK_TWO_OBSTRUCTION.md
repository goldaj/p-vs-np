# Fixed-split rank-two obstruction

This is a new fixed-split supplement to the rank-transfer study, not a second OpenGoat submission or a Lean certificate.

For a rank-one tensor at the old cut J, its flattening at K is a Kronecker product (up to row/column permutations) of the two factors' internal flattenings. Therefore the exact worst transfer at rank one is the product of those two matrices' maximal ranks. Equivalently, if q(S) is the product of alphabet sizes on S, it is the minimum of q(K), q(K complement), q(J symmetric difference K), and q(J symmetric difference K complement). Multiplying this cap by r gives a valid rank-r upper bound, but not an exact formula even after applying the target dimension cap.

## Universal defect for two terms

Consider A0,A1 of size a by b and B0,B1 of size b by a over a field, for 3a/2 < b < 2a. The matrix M=A0⊗B0 + A1⊗B1 has size ab by ab. The old rank is at most two and the rank-one product bound after transfer is a², so the resulting dimension-capped estimate merely gives ab.

There are vectors u,v in the b-dimensional input space, not both zero, satisfying A0u=0, A0v+A1u=0, A1v=0. Indeed there are 2b unknowns and only 3a homogeneous equations. If u and v are dependent, a nonzero vector in their span belongs to the common kernel of A0 and A1. Tensoring that vector with any vector in the a-dimensional domain of B gives a kernel of dimension at least a.

Otherwise let (w,z) range over pairs from the a-dimensional domain of B satisfying B1w=B0z. This space has dimension at least 2a−b. The map (w,z) ↦ u⊗w+v⊗z is injective because u,v are independent, and M kills its image by the displayed equations. Hence rank M ≤ ab−(2a−b) in every case and every characteristic.

## Sharp infinite family

For odd a≥3 take b=(3a+1)/2. Use A0,A1 as block matrices with one size-one pair and (a−1)/2 size-two pairs: on the pair of row size s the blocks are respectively [I_s | 0] and [0 | I_s], both s by s+1. Use B_i=A_i transpose. The resulting opposing flattening decomposes into blocks indexed by ordered size pairs (s,t) after permuting rows and columns. These blocks have shape s(t+1) by (s+1)t and have full smaller rank: the (1,1) and (2,2) determinants are respectively 1 and −1; both rectangular orientations have a 3×3 minor of determinant 1. This follows by explicit elimination on the four fixed blocks. Exactly (a−1)/2 blocks have one excess column, the others have no kernel. Thus rank M=ab−(a−1)/2=ab−(2a−b), which proves sharpness for this family in any field. For (a,b)=(3,5) this is 14 rather than the naive cap 15.

This does not claim optimal rank for other profiles or new arithmetic circuit lower bounds.
