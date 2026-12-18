# Integer error bound for 13 affine rectangle slots

Let (A) be the 24-by-30 nonincidence matrix of the nonorigin points in AG(2,5). For any sum (S) of at most 13 legal rectangle indicators, the entrywise absolute mass of (E=S-A) is at least **33**. If the total area is at most 585, the union misses at least **12** available cells and covers at most **564** of the 576. Conversely, if the union covers all available cells, the total area is at least **609**. There is no assumption of a specified opening, maximal rectangles, or distinct slots. This does not exclude every 13-rectangle cover.

## Proof

The exact Gram computation in [RANK_OBSTRUCTION.md](RANK_OBSTRUCTION.md) gives `AAᵀ = 5I + 19J`: a point lies on six of the 30 lines, and every pair of distinct points shares one line. Hence for any real vector (x), `‖Aᵀx‖₂² ≥ 5‖x‖₂²`.

As long as any row or column of the current error matrix has absolute mass at least 3, clear that entire row or column. Each operation removes at least three units of absolute mass and changes the matrix by rank at most one. Let (h) be the number of operations and (E') the residual. Then the original mass is at least (3h), and `rank(E−E′) ≤ h`. All row and column absolute sums of (E') are at most two because the entries are integral.

Weighted Cauchy–Schwarz bounds the residual norm. For each column (j), `|(E′ᵀx)ⱼ|² ≤ (∑ᵢ |E′ᵢⱼ|)(∑ᵢ |E′ᵢⱼ| |xᵢ|²)`. Summing over the columns and using the row and column bounds gives `‖E′ᵀx‖₂² ≤ 4‖x‖₂²`. It follows that `(A+E′)ᵀx ≠ 0` for every nonzero (x), since `√5 > 2`. Thus (A+E') has rank 24. But (S) has rank at most 13, because each rectangle is an outer product of its two shore indicators. Since (A+E'=S-(E-E')), we have `24 ≤ 13+h`, so (h≥11). This proves the claimed absolute mass bound.

If (u) is the number of missing available cells and (d) is the number of extra incidences on covered cells, the absolute mass is exactly (u+d), and total area is (576-u+d). For area at most 585, `33 ≤ u+d ≤ 9+2u`, so (u≥12). For full coverage (u=0), giving area at least 609.

The same argument in affine-plane order (q) uses `AAᵀ=qI+(q²−q−1)J` and clearing threshold `ceil(√q)`. With (k≤q²-1) rectangles, absolute error is at least `(q²−1−k)·ceil(√q)`. A preliminary parallel-class argument suggested extending the full-cover certificate to partial covers; the clearing argument strengthens that bound without requiring a parallel-class computation.

Status: analytical derivation with verified Gram inputs, not Lean-certified and not a new OpenGoat submission to the already adopted survey.
