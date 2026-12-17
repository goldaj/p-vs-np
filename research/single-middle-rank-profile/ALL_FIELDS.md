# The one-middle rank floor and equality case are field-independent

The full Jordan rank profile in [the companion report](REPORT.md) uses characteristic zero. The sharp bound and equality classification do not. Over any field, for square q×q matrices A,B and the tensor flip S,

    rank(I−(A⊗B)S) ≥ q(q−1)/2,

and equality holds exactly when AB=I. In particular this extends the rational one-middle lower bound and also classifies its sharp factors.

Extend scalars algebraically; rank is unchanged. Perform the same stable-image reduction as in the companion report: every fixed vector lies in U⊗W, dimensions d,d, where factor maps are invertible. Identify these spaces by A. The restricted map now sends e_i⊗e_j to e_j⊗M e_i for a triangular M on d dimensions. In the basis grouped by unordered pairs {i,j}, order blocks by largest index and then sum of indices. Off-diagonal triangular terms strictly decrease the order, while the diagonal block for i≠j has I−F diagonal entries both 1 and therefore rank at least one, in every characteristic. The singleton block i contributes rank one unless its eigenvalue is 1. Rank of this block triangular operator is at least the sum of ranks of its diagonal blocks: select a nonzero minor of full rank in each diagonal block, and combine them to a block triangular minor. Hence fixed-space dimension is at most d(d+1)/2, giving the bound. Equality forces d=q and all eigenvalues of M equal to 1.

If this unipotent M is not identity, choose an invariant two-dimensional subspace spanned by e₁,e₂ with M e₁=e₁ and M e₂=e₂+e₁ and extend to a triangular basis. Group all four tensors in this first square into one diagonal block. There (I−F)(e₁⊗e₂)=e₁⊗e₂−e₂⊗e₁, while (I−F)(e₂⊗e₁)=e₂⊗e₁−e₁⊗e₂−e₁⊗e₁. Those images are independent, including in characteristic two. Its rank is therefore at least two rather than the single unordered-pair unit expected for equality; all remaining blocks retain the previous bounds. This contradiction forces M=I, equivalently AB=I. Conversely when AB=I the map is conjugate to the ordinary swap, whose difference from identity has rank one on each two-dimensional distinct-index pair and zero on singleton positions.

Exact GF(2) enumeration of all matrix pairs through q=3 corroborated the assertion: 4; 256; and 262,144 pairs respectively, with 1,6,168 equalities. These are counts of all pairs, including singular matrices. No formal check or new external submission is claimed.
