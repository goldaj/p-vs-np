# Exact unshifted ternary product ranks through four sites

This is an independent small-case derivation related to the product dictionary in [OpenGoat's common-site question](https://opengoat.com/c/pnp/t/4d714b961f44). It is not a new verdict on the weighted matching question or the shifted seven-site problem. We use **containment in a linear span**, not merely occurrence of the desired monomial with a nonzero coefficient.

Write M_s = X1⋯Xs. Each dictionary word is a product of 1+z_i X_i with z_i in {-1,0,1}. Then

| s | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| Unshifted rational rank | 1 | 2 | 3 | 5 | 9 | 14–15 |

## Deletion bound and coefficients of a shared group

Group a representation by the last sign. Denote the polynomials after deleting that variable by P+, P0, P−, where each is the weighted sum from its group. Comparing the constant and linear coefficients in the deleted variable gives
`P+ + P0 + P− = 0` and `M_(s−1) = P+ − P−`. Thus the three two-group representations of the next smaller monomial are
`P+ − P−`, `2P+ + P0`, and `−2P− − P0`.
Each combined support needs at least R(s−1) terms, even allowing duplicates across groups. Summing yields `R(s) ≥ ceil(3 R(s−1)/2)`. If a two-group representation meets that minimum, all terms are distinct with nonzero coefficients; the dictionary columns on such a minimal support are linearly independent. On a shared group the two representations scale its coefficients by a factor of 2 or its reciprocal for a plus or minus group; for a zero group they negate them.

## The equality cases at two and three sites

R(1)=2 by subtracting 1 from 1+X and because every word has constant one. At s=2 with three words, deletion forces group sizes (1,1,1). The constant terms give equal coefficients a in the + and − groups and −2a in the zero group. If their remaining one-dimensional signs are u+,u−,u0, scalar comparison gives
`u+ + u− = 2u0` and `a(u+ − u−)=1`. The two nonzero groups must have opposite ±1 signs, and u0=0. Thus the two minimal supports consist of the constant and a parity pair of fully active words. The equal-parity pair has weight +1/2 per word and constant coefficient −1; the unequal-parity pair has weight −1/2 per word and constant +1. These supports intersect only at the constant.

At s=3 with five words, the group sizes must be a permutation of (2,2,1). Each pairing of the singleton group with another group yields a minimal s=2 support. If the singleton belongs to a plus or minus group, doubling its shared coefficient is impossible: on a common word it either stays fixed on an identical support or changes sign on the constant when two different supports are used. So the singleton is in the zero group, its word is constant, and the two minimal s=2 supports must be opposite. Restoring the third coordinate yields exactly the two four-word parity classes on {±1}³, each accompanied by the constant. These do represent M_3: the four nonconstant words in the parity-ε class have all intermediate moments zero, constant sum 4, and top coefficient 4ε. Give them weight ε/4 and the constant weight −ε. The two supports intersect only at the constant, and each has unique coefficients.

## Excluding eight at four sites

The recurrence gives R(4)≥8. At equality the groups have sizes (3,3,2) in some order. Pairing the size-two group with each size-three group gives two minimal three-site supports sharing **two** distinct words. They must be the same support, since the different parity supports intersect only in the constant. Uniqueness forces the same coefficients on both shared words. But the deletion identities require nonzero coefficients to change sign or to double (possibly in reverse), a contradiction. Nine terms suffice via the product of two independent two-site representations. The recurrence and a two-plus-three-site product give 14 ≤ R(5) ≤ 15.

## Independent finite check

`node check.mjs` enumerates 27 three-site words and all supports of sizes one through five. It confirms exactly two five-word supports, with disjoint two-element subset menus, and the absence of the required shared coefficient scalings. Rank is tested over F_257: for up to five dictionary columns plus the target, all square minors of size ≤6 have absolute value ≤6^3=216 by Hadamard, so a minor is zero over Q exactly when its residue is zero. Dependent supports are irrelevant to minimality. Coefficient comparison in the modular witness filters is necessary for rational compatibility because minimal sizes here have nonzero pivot minors modulo 257. This check is not a Lean theorem and no OpenGoat submission was made.
