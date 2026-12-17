# Exact rank profile with one middle-cut product

This is a refinement of the [checked rational one-middle lower bound](https://opengoat.com/c/pnp/t/08b4a58a0be6), not a new unconditional bound for [arbitrary mixtures](https://opengoat.com/c/pnp/t/807683fe9af7). Fix the middle product, with factors A and B viewed as q×q matrices in the orientation making its 12|34 flattening F=(A⊗B)S, with S exchanging the two input factors. The fewest 12|34 products then equals rank(I−F).

Over any characteristic-zero field, extend scalars to an algebraic closure without changing rank. Form the Jordan list (λ_i,n_i) of the nonzero primary part of AB. Then

    nullity(I−F) =
      sum over i<j with λ_i λ_j = 1 of min(n_i,n_j)
      + sum over i with λ_i=1 of ceil(n_i/2)
      + sum over i with λ_i=−1 of floor(n_i/2).

**Reduction, including singular factors.** Since F²=AB⊗BA, a fixed vector lies in the stable image of F², equal to U⊗W for the stable images U,W of AB and BA. The factor maps A:W→U and B:U→W are isomorphisms: the relevant compositions are invertible, and both dimensions therefore agree. Identify W with U by A; the action is now F(x⊗y)=y⊗M x on U⊗U, with M=AB restricted to U. Nothing in the zero-primary part can contribute a fixed vector.

**Distinct blocks.** F exchanges the spaces for ordered block-pairs i,j and j,i. Fixed vectors are determined by one component fixed by F²=M⊗M. Equivalently a matrix intertwines one Jordan block with the inverse transpose of the other. The dimension is zero when their eigenvalues are not reciprocal and min(n_i,n_j) otherwise: an intertwiner between single nilpotent blocks is determined by the image of a cyclic vector, killed by the corresponding nilpotent power. Inverting and transposing a nonzero single block preserves its length and inverts its eigenvalue.

**Same block.** Only λ=±1 matters. Write M=λ exp(N) with N the nilpotent logarithm of its unipotent part, hence also a single block. Conjugation by I⊗exp(−N/2) sends F to λ(exp(N/2)⊗exp(N/2))S. The exponential part commutes with S and is unipotent. Thus take swap eigenvalue λ on the kernel of N⊗I+I⊗N. For N e_i=e_(i−1), this kernel has dimension n by the same single-block intertwiner observation. A basis is the diagonal alternating tensors ∑_(i=0)^j (−1)^i e_i⊗e_(j−i), j from 0 to n−1. They have swap signs (−1)^j and give the claimed ceilings/floors.

In particular **equality in the existing one-middle lower bound holds exactly when AB=I** in this orientation. The total nullity is bounded by q(q+1)/2; equality requires full stable dimension, all blocks have length one (larger diagonal blocks already lose dimension), and all eigenvalues are +1. Conversely AB=I makes F similar to the ordinary swap.

[Exact rational checker](check.cjs) compared the profile to elimination on 5,050 block matrices up to q=5 with eigenvalues −2, −1, 0, 1, 2 (A=I). The checker is not a Lean theorem and the argument does not address decompositions with more than one middle product.
