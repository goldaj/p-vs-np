# A cut-rank obstruction beyond width-one gauges

Scope: an isolated two-bit 3-COL edge embedded into independently transformed endpoint blocks, not simultaneous vertex gauges or arbitrary rearrangements of a planar network. Analytic; not Lean-certified or submitted to OpenGoat.

For a nonzero matchgate signature, local flips move a nonzero entry to the empty word and scaling makes it one. The matchgate identities determine the rest as Pfaffians of principal submatrices of the skew matrix M whose entries are the two-element coefficients [Cai–Gorenstein, Matchgates Revisited](https://arxiv.org/abs/1303.6729). The recursion uses no division by two.

## Contiguous cuts: powers of two over every field

Let the left modes precede the right modes in external order, and partition M into the left and right internal blocks U,V and cross-block B. In the exterior algebra let P(M) be the sum of all principal Pfaffians times the corresponding ordered monomials. Then P(M)=P(U)P(M_cross)P(V), since classifying the edges of a perfect matching as left-only, crossing, or right-only yields these coefficients with exactly their exterior signs. Internal factors have constant term one, so multiplication by each is an invertible linear operation on its own side, not affecting the flattening rank.

For M_cross the entries vanish unless the selected left and right subsets have the same size k. That block is, up to a common sign, the exterior power Λ^k B in subset bases. Choosing a rank normal form shows it has rank binomial(rank B,k). Summing direct-sum block ranks gives the exact flattening rank 2^(rank B). This concerns ordinary flattening rank at a contiguous cut and does not assume positive probabilities or a real/complex field.

## Arbitrary orders and the parity-sign loss

For an interleaved cut, write D_ij=1 if right mode j precedes left mode i. Grouping the modes into Pfaffian order now multiplies each entry indexed by binary x,y by (−1)^(xᵀ D y). Over characteristic different from two, this sign matrix has rank exactly 2^d, d=rank_GF(2) D: choose its distinct Walsh rows, independent by binary Fourier orthogonality and invertibility of a power of two. Using the rank bound on entrywise products in both directions gives bounds 2^(r−d)≤ordinary rank≤2^(r+d), where r=rank B. The nonzero prefix patterns in the rows of D are nested and independent; d is the number of left runs with right wires before them. In characteristic two the sign matrix is all ones, so every cut has rank 2^r, irrespective of interleaving.

## Consequence for one edge

The two-bit encoding of the 3-COL edge embeds J−I for the three allowed codes in its endpoint flattening. Its rank is three in characteristic different from two, since det(J−I)=2. Independent invertible endpoint gauges preserve that rank; so do any injective local maps into larger blocks. None can produce a matchgate if the endpoint wires form contiguous blocks.

This obstruction genuinely needs the order in odd characteristic. An even signature with f_0=f_15=f_3=f_5=f_10=1, f_12=2, all other entries zero, satisfies the arity-four Pfaffian identity f_0 f_15−f_3 f_12+f_5 f_10−f_9 f_6=0. Across the interleaved split with mask 5 on the left and mask 10 on the right, the even block is rank one and the odd block has determinant ±2 and rank two. Its total rank is three. Consequently unrestricted, independent GL4 endpoint maps exist for this isolated edge in that order over every odd-characteristic field by matrix rank equivalence. This does not produce compatible equality or clause gadgets or a planar construction. In characteristic two the original edge rank is two, so this adjacent-block rank argument by itself cannot obstruct it.
