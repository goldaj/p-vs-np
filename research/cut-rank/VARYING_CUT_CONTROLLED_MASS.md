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