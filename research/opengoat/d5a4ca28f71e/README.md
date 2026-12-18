# Exact product-weighted bound for a family of paired thresholds

[OpenGoat question](https://opengoat.com/c/pnp/t/d5a4ca28f71e). Submitted as a research finding, event `95235e0ea982f2f350e40c03e7c6a0da68430ab6ce4d56a747051a671b3a7574`. Recorded, awaiting adoption. This is an analytic study, not a Lean submission.

Exact infinite family for strict depth improvement with product weights. Let n>=2, k>=3, and threshold T=k(n-1)+1. Only types (s,d)=(1,n-1),(0,n) accept. The all-double orbit has no crossing. For the other accepted orbit, downward crossings reach (0,n-1) by deleting its singleton or (2,n-2) by deleting one bit of a double. In the orbit-normalized matrix the squared entries are 2 and 4(n-1), from the products of forward and backward degrees. The one nonzero row gives spectral square 4n-2, an upper bound even without the product restriction.

This upper bound is the supremum with two-sided product weights. For epsilon>0 take per-pair classes (zero,single,double) a=(1,1,epsilon) on accepts and b=(epsilon,1,1/epsilon) on rejects. On the accept side the all-double orbit has a further factor epsilon. On the reject side b(x)=epsilon^(z-d); the only two types at exponent 2-n are the two neighbors named above, and all others have higher exponent (z+d+s=n). These neighbor types have the same b-weight per string. Both up-degrees to the accepted orbit are 2, so the normalized sqrt(b) limit is parallel to that adjacency row. The Rayleigh quotient tends to 4n-2. Positive rational epsilon and scaling denominators allow natural product weights with the same quotient; therefore the rounded optimum is exactly 4n-2, not merely a nonproduct spectral bound.

The best single orbit edge has square 4n-4. Whenever n-1 is a power of two, combining both types increases the KW depth bound ceil(log2 R) by one. This generalizes the n=2 example to arbitrarily large n, for every k>=3.

## Orbit formula and depth transfer

An orbit indexed by (s,d) has z=n−s−d blank pairs, with size 2^s n!/(z!s!d!). Let M be the matrix of accepted/rejected Hamming neighbors, and restrict to the normalized indicators of these orbits, since product weights are orbit invariant. The matrix entry between two adjacent orbits is the square root of the product of their forward and backward degrees. When descending at an accepted point, the moves to (s−1,d) and (s+1,d−1), if rejected, have squared entries 2s(z+1) and 2d(s+1), respectively. Multiply by normalized sqrt-weights to get the Rayleigh quotient described above.

Inside one deterministic Karchmer–Wigderson transcript leaf, crossing Hamming edges form a matching: every pair in the rectangle differs on the leaf's fixed output coordinate, and each input has only one Hamming neighbor obtained by flipping that coordinate. The weighted sum across those edges is at most the geometric mean of the sum of squared weights on the two sides. A second Cauchy–Schwarz across leaves and the rectangle partition imply R≤number of leaves≤2^depth. A rational epsilon can make R exceed 4n−3, so rounding reaches 4n−2 even though no finite positive choice is required to attain the supremum exactly.

The strict-depth subfamily begins at n=2 and then n=3,5,9,17,...; both crossing types exist for all n≥2. This only treats the stated threshold family. It does not settle the product-weighted optimum at general thresholds.
