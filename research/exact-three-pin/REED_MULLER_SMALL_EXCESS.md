# Small excess in exact-width pinning via Reed–Muller weights

For exact clause width k≥2 on n≥k+3 variables, a uniquely satisfiable CNF requires **at least 2^k+2 clauses**. At n=k+3 this is exact: the [small-dimension construction](HIGHER_WIDTH_LOWER_BOUND.md) attains 2^k+1 at n=k+2, and one more full-width clause pins one freshly introduced variable when k−1 old bits are zero. This also supplies a non-enumerative alternative to the [seven-variable width-four exclusion](WIDTH_FOUR_SEVEN_OPTIMUM.md). At n=8,k=4 the bounds are now 18 and 19; we do not claim which is exact.

Normalize the unique satisfying assignment to zero. Write D=2^(n−k)≥8. Assume m=2^k+1, the preceding case m≤2^k having been excluded by the [high-character argument](HIGHER_WIDTH_LOWER_BOUND.md). Let M be the number of forbidden cubes covering each point, and put f=M−1. Every cube's indicator is an integer multilinear polynomial of degree k; hence f has degree at most k both over the reals and after reducing coefficients modulo 2. At 0, f=−1; at all other points f is nonnegative, with total excess D+1.

The binary word f modulo 2 lies in RM(k,n), is nonzero at 0, and has Hamming weight at most D+2. The binary Reed–Muller minimum and second weight are D and 3D/2 in the relevant range 2≤k≤n−2; use the [Kasami–Tokura low-weight classification](https://doi.org/10.1109/TIT.1970.1054545) and its [weight-enumeration extension](https://doi.org/10.1016/S0019-9958(76)90355-7). As D+2<3D/2, its support A has size D. It is an affine flat by the [minimum-word classification](https://doi.org/10.1016/S0019-9958(70)90214-7). For completeness, this last property follows directly from minimum distance: the derivative in any direction is a degree-at-most-(k−1) Boolean polynomial, so its support A symmetric-difference (A+a) is empty or has size at least 2D. Consequently translates of A either equal A or are disjoint from it. Since 0∈A, every a∈A gives an intersecting translate, so A is closed under addition.

The D−1 nonzero points of A consume at least one unit of excess each. The two remaining units must be an even bump at a single z≠0, possibly within A; otherwise the parity support would change. Therefore f=1_A−2δ_0+2δ_z as a real function. For a character indexed by S with |S|>k, its unnormalized Fourier sum is zero, giving
```
0 = D * 1[S belongs to A-perpendicular] − 2 + 2 χ_S(z).
```
If χ_S(z)=−1 the right hand side is either −4 or D−4, both nonzero. Thus χ_S(z)=1 for every such S. Using the full coordinate set and the full set minus coordinate i, their product gives the singleton character at i, so every bit of z is zero. This contradicts z≠0.

This is an analytic extension using standard coding-theory results, not a Lean theorem or an OpenGoat submission. Clauses have exactly k distinct variables; allowing shorter clauses changes the problem.
