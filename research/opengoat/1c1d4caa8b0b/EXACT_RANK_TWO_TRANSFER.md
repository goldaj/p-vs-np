# Exact rank-two transfer between prescribed cuts

For matrices A_i of shape a×b and B_i of shape c×d, over any field, consider
`M=A_0⊗B_0+A_1⊗B_1`, the crossed-cut flattening of an old-cut rank-at-most-two tensor. If the two rectangles have the same orientation, or one is square, one tensor product can already attain min(ac,bd). Otherwise swap the sides or factors to arrange b>a and c>d. Form the balanced lists S,T of lengths b−a and c−d summing to a and d respectively; each list consists of its average rounded down or up with the exact sum. Then the **exact** maximum rank of M is

`sum_{s in S, t in T} min(s(t+1),(s+1)t)`.

The balanced shift pencils attain the bound by the block argument in GENERAL_SHIFT_CONSTRUCTION.md; this gives an integer construction with full-size minors in all the necessary blocks of determinant ±1. The proof of optimality is below.

## Balanced shifts have dense orbit

Work first over the algebraic closure, preserving all matrix ranks under the extension. Write P_h^(s) for the s-by-(s+1) shift block [I_s | 0] for h=0 and [0 | I_s] for h=1. The two a-by-b block-diagonal shift matrices P_h have a dense joint orbit under independent invertible row and column transformations applied simultaneously to both.

In detail, show that the differential at the identity of (U,V) ↦ (U P_0 V, U P_1 V) is onto. On the block from size t to size s this asks to realize arbitrary E_0,E_1 as X P_h^(t)−P_h^(s)Y, changing the sign of the column tangent variable for convenience. Here X is s×t and Y is (s+1)×(t+1). The equations for Y from E_0 and E_1 agree on internal rows exactly when

`X[i,k]−X[i−1,k−1] = E_0[i,k]−E_1[i−1,k],   1<=i<s, 0<=k<=t`,

where the two out-of-range X columns vanish. Along each diagonal of X the equations are simple consecutive differences. They can simultaneously prescribe both endpoints only if a left condition at (i0,0), i0>=1, reaches a right condition at (i1,t−1), i1<=s−2. Reaching it requires i1=i0+t−1 and hence s>=t+2, excluded by balanced block sizes. In the case t=0 balance gives s<=1, so there is no internal row condition at all. Thus each diagonal can be solved, and Y follows from the original equations. This works over every characteristic.

For clarity, the differential criterion does not require a characteristic-zero assertion: fix all source coordinates outside a square invertible Jacobian minor at the identity. The resulting formal map has an invertible linear part and admits a formal inverse by solving homogeneous terms successively. Hence no nonzero polynomial vanishes on the image of the orbit map; the domains of invertible U,V are open and contain the identity. Transposing proves density for the second tall pencil.

## Conclude the upper bound

On the product of the two dense orbits the rank is constant: separate row and column changes of basis on the A and B pencils act on M by corresponding invertible Kronecker multipliers. Every larger minor therefore vanishes on a dense subset of the full affine parameter space and is identically zero. This bounds all pairs, including over the original field. For the transpose-symmetric profile (c,d)=(b,a), the expression simplifies to ab−uv, where u,v count the two balanced row sizes.

Seven independently checked GF(2) profiles (1,792 seeded random pairs plus explicit witnesses) matched the upper bound, including A shape 3×5 and B shape 7×4 with maximum 19 rather than the dimension cap 20. The finite checks are not the reason the proof is universal. This is GitHub-only, not a second OpenGoat submission and not a Lean certificate.
