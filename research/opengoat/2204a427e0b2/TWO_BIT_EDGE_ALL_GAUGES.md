# Independent binary gauges of the two-bit 3-COL edge

**Independent analytic follow-up; not a Lean certificate or an OpenGoat submission.** In [the house question](https://opengoat.com/c/pnp/t/2204a427e0b2), existing work concerns common gauges over C or the same per-position gauges at both ends over small fields. Here each of the four wires may have its own invertible binary gauge.

Give weight one to each of the six ordered unequal pairs of codes 00,01,10 and zero to all other pairs. Applying G=[[0,1],[1,−1]] on all four legs expands this tensor to
`e_0110 + e_1001 − 2 e_1111`.
Changing which of the four codes is forbidden only conjugates by local bit flips at both ends. The following proves a more general statement: for nonzero α,β, the tensor T=α e_0110+β e_1001+γ e_1111 is locally matchgate-equivalent if and only if the field has characteristic other than two and γ=0.

## Characteristic other than two

If γ=0, local flips give a weighted equality tensor. Independent diagonal scalings make its two entries equal to one, and Hadamards produce the even-parity signature scaled by two. The skew matrix with every entry above the diagonal equal to one has Pfaffian one on every even principal subset, hence supplies this signature up to scale.

Suppose γ≠0 and a parity gauge exists. Work over an algebraic closure, and conjugate the local parity operator diag(1,−1) back along each gauge. Their product fixes T up to sign. Across the split of legs {0,3}|{1,2}, each flattening space is precisely span{e_00,e_11} (the 2×2 coefficient determinant is −αβ). The only decomposable lines therein are its two axes. A product operator preserving that space on either side must either fix the two axes (then both local factors are diagonal) or swap them (both antidiagonal). An antidiagonal on just one pair of legs sends one of the nonzero complementary words to the absent word 0000. Swaps on both pairs send the nonzero e_1111 to e_0000. These transformations are monomial and there is no cancellation. Hence all local parity operators are diagonal. Their opposite eigenvalues are distinct, so the original local changes of basis were monomial.

## Characteristic two

A parity image would give parity-graded dimension-two row and column spaces at the same split, because each fixed column or row has a single compatible parity in the other index pair. Independent local changes preserve the fact that there are exactly two decomposable lines over the algebraic closure. If either space had one even and one odd dimension, choose a diagonal generator E and an antidiagonal generator O. Their determinant polynomial det(xE+yO)=a x²−b y² is either identically zero or has only one projective root in characteristic two. Neither case has exactly two decomposable lines. Thus each space lies in a single parity class. Its two product vectors have singleton support, forcing all local gauges to be monomial.

## Conclusion and finite check

Whenever the gauges are monomial, no arity-four matchgate identity in any external wire order can hold: for the original canonical support the complementary product αβ is the only nonzero term. Under local bit flips and nonzero rescalings the identities remain equivalent (per equation each coordinate has fixed combined exponents, and flips preserve difference positions). For the actual edge weight γ=−2, both cases rule out every width-one independent gauge.

[Primary reference for the parity and Pfaffian identities: Cai–Gorenstein, Matchgates Revisited](https://arxiv.org/abs/1303.6729). The accompanying enumeration tests all unordered pairs of projective row directions on each wire, quotienting out rescalings and row swaps, and all 24 output wire orders. In GF(2/3/5/7) the counts are 81/1,296/50,625/614,656 gauge orbits, with exactly one parity orbit and no matchgate orbit in each case.
