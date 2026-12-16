# Variable-cut product sums under a bound on cancellation

Consider the graph phase F(x)=(-1)^(Σ_{uv∈E} x_u x_v) on m Boolean vertices with uniform probability measure. Suppose every allowed balanced cut has crossing adjacency rank at least r₀ over F₂. In any exact real expansion F=Σᵢ Tᵢ into products of functions on the complementary sides of allowed cuts (the cut can vary by term),

1. Σᵢ‖Tᵢ‖₂ ≥ 2^(r₀/2).
2. If Σᵢ‖Tᵢ‖₂² ≤ K, the number s of terms satisfies s ≥ 2^r₀/K.

These supply an obstruction for an orthogonal expansion or bounded cancellation, not for the unrestricted integer-circuit question.

## Exact spectral argument

For a fixed cut with sizes a,b, internal edges only multiply rows or columns of the phase matrix by signs. Ignore those signs and write M(u,v)=(-1)^(uᵀ Bv) for crossing matrix B. Row inner products are 2^b when Bᵀ(u+u′)=0 and zero otherwise by character orthogonality. Thus MMᵀ decomposes into all-one blocks of size 2^(a−r) scaled by 2^b, where r is the rank of B. Its largest eigenvalue is 2^(m−r). Therefore, using the counting-measure singular norm and converting both sides to uniform measure, any product T=f(u)g(v) satisfies |〈F,T〉|≤2^(−r/2)‖f‖₂‖g‖₂=2^(−r/2)‖T‖₂.

Apply this bound separately at the cut used by each Tᵢ. Then 1=〈F,F〉≤2^(−r₀/2)Σᵢ‖Tᵢ‖₂. Cauchy–Schwarz gives (Σᵢ‖Tᵢ‖₂)²≤sK, proving the claims.

## Consequences and the unresolved case

- An orthogonal expansion has K=1. The same upper bound on K holds if all pairwise term inner products are nonnegative, since 1=‖Σ Tᵢ‖₂²≥Σ‖Tᵢ‖₂². Thus s≥2^r₀ for either class.
- If each factor takes pointwise magnitude ≤2^b, the first inequality gives s≥2^(r₀/2−2b). Polynomial bit length does not guarantee a useful bound: b can already exceed r₀/4, and large signed terms can cancel.
- In the C4-free subcubic case, [the crossing-matrix result](SUBCUBIC_C4_FREE_RANK.md) supplies a lower bound floor-free r≥22E_cut/117 when an independent edge-expansion estimate gives E_cut. It does not assert such expansion for arbitrary graphs.
- A fixed-cut rank argument cannot in itself bound a sum whose cuts vary, and this argument does not eliminate the cost of K in the signed case. There is no P versus NP conclusion.

This note is analytic, not verified in Lean or submitted as an OpenGoat solution to the unrestricted varying-cut problem.
## Sharp bounds with an approximation error

Let G=Σᵢ Tᵢ and ‖F−G‖₂≤ε<1. Then Σᵢ‖Tᵢ‖₂≥(1−ε)2^(r₀/2), by taking the inner product with F. If a cut of rank r₀ is allowed, this is sharp for real factors. Partition its row cube into the 2^r₀ cosets of ker(Bᵀ). On each coset, after removing internal edge signs, the rows are identical. Each coset therefore gives one separated summand, supported on its own row coset, of norm 2^(−r₀/2). Multiply each by 1−ε for equality.

If the pairwise term inner products are nonnegative, the exact minimum number of terms is ceil((1−ε²)2^r₀) when a minimizing cut is allowed. Set q=‖G‖₂>0. Expanding the error yields 〈F,G〉/q≥(q+(1−ε²)/q)/2≥sqrt(1−ε²). The spectral bound and Cauchy–Schwarz give 〈F,G〉/q≤sqrt(s)2^(−r₀/2), since Σᵢ‖Tᵢ‖₂²≤q². Conversely retain that many cosets from the exact expansion. The error squared is the fraction of omitted cosets and factors remain integer-valued. In particular ε=0 attains both original bounds. Real-valued scaling for the mass claim does not imply integer attainment for arbitrary ε.

A further sufficient condition is available without a uniform rank estimate: for unit-normalized nonzero summands let λ>0 be a lower bound on the smallest eigenvalue of their Gram matrix. At term i's cut let the crossing rank be rᵢ. Then Σᵢ2^(−rᵢ)≥λ(1−ε²). Indeed q²≥λΣᵢ‖Tᵢ‖₂² and apply weighted Cauchy–Schwarz to the termwise spectral bounds. A certified λ is required: cancellation or linear dependence may make it small or zero. This condition does not resolve the unrestricted problem.

## Grouping terms by common cut

Write G=Σⱼ Gⱼ, where each group uses a single cut of crossing rank rⱼ, and let dⱼ be the ordinary matrix rank of Gⱼ at that cut. The target's uniform-measure flattening has 2^rⱼ equal nonzero singular values 2^(−rⱼ/2); this was calculated above. If X is the column space of Gⱼ and P_X is its orthogonal projector, then ⟨F,Gⱼ⟩=⟨P_X F,Gⱼ⟩. The squared Frobenius norm of P_X F is at most min(dⱼ,2^rⱼ)2^(−rⱼ). Thus |⟨F,Gⱼ⟩|≤aⱼ‖Gⱼ‖₂ with aⱼ²=min(dⱼ,2^rⱼ)2^(−rⱼ). This rank may be smaller than the number of terms in that group.

For ‖F−G‖₂≤ε<1, it follows that 1−ε≤Σⱼ aⱼ‖Gⱼ‖₂. If Σⱼ‖Gⱼ‖₂²≤K_group, then Σⱼ aⱼ²≥(1−ε)²/K_group. If instead the normalized nonzero group Gram matrix has least eigenvalue at least λ>0, the sharper bound is Σⱼ aⱼ²≥λ(1−ε²), by the same normalized correlation argument as above. This lets cancellations inside one cut occur *before* measuring its norm. It does not bound arbitrary cancellation between cuts.

At the level of truth tables, the dⱼ rank terms can even have integer factors for an integer group. If UMV=D is a Smith normal form with unimodular U and V, express M as the sum of (D_ii U⁻¹e_i)(e_iᵀV⁻¹) over the nonzero diagonal. Rank subadditivity supplies the matching lower bound. This compression makes no polynomial-size or magnitude guarantee for factors given as circuits.
