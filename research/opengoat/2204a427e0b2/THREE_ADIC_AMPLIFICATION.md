# Exact 3-adic amplification of the fixed-support witness

This is a follow-up to the [pairing-rank threshold](PAIRING_RANK_THRESHOLD.md), for the normalized ±1 Walsh submatrix of the explicit ten-mode witness. It is not a new OpenGoat submission or a Lean proof.

The witness has rational rank 11 and rank 10 over F₃. Over the local ring ℤ₍₃₎, its ten smallest nonzero Smith factors are therefore units. The last nonzero factor has valuation one, not merely positive valuation:

1. Each nonzero maximal minor is an order-11 minor of the full order-16 Walsh matrix.
2. Since H⁻¹=H/16 and |det H|=16⁸, Jacobi's complementary-minor identity gives its absolute determinant as 16³ times an order-5 complementary absolute determinant.
3. The [exact enumerator](walsh_d4_minors.js) gives {0, 16, 32, 48} for the order-5 absolute determinants. A nonzero order-11 minor is divisible by 3 (the rank over F₃ is 10), so its complement must have absolute determinant 48. Thus every nonzero maximal minor has 3-adic valuation one.

For t independent copies in disjoint block order, the normalized cut matrix is the t-fold Kronecker power, up to permutations. On every nonzero entry the parity of the full selected mask in each copy is even, and each left/right shore of each supported local mask is even. This makes the rearrangement of blocks introduce no rank-relevant sign. Take the tensor products of invertible Smith row and column transformations over ℤ₍₃₎. The nonzero resulting diagonal entries have valuations obtained by choosing 0 (ten choices) or 1 (one choice) in each of t factors. Thus valuation j has multiplicity C(t,j)·10^(t−j), for j=0,…,t. Their sum is 11^t, and the valuation-zero term is 10^t, recovering the two characteristic ranks. The same valuations hold after unit row or column scaling at 3; arbitrary nonunit rescaling is not covered.

As a check, t=2 gives 100 unit factors, 20 factors of valuation one, and one factor of valuation two. These describe the specific normalized matrices and do not imply a lower bound for general circuits.
