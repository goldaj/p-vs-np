# One extra coordinate kernel: the exact ambient threshold

Fix h≥2 and a nonzero symmetric Boolean table of degree d≥1 in n bits, over GF(2). Each term ignores one block of h distinct coordinate positions. The minimum ambient dimension permitting an exact expression with at most d+2 terms is

    (d-1)h + ceil(3h/2).

More precisely, for a table of the stated degree on n bits, existence is equivalent to n at least that threshold. For d+1 terms the threshold is (d+1)h, so the gap of floor(h/2) dimensions is an interval where the exact minimum is d+2 terms. These assertions are about the fixed symmetric table, not a lower bound against all approximate MOD3 decompositions.

By [the transversal criterion](COORDINATE_KERNEL_OPTIMALITY.md), for m=d+2 the ignored blocks must have a hitting-set number at least m−1. If a point belongs to three blocks, or if two disjoint pairs of blocks intersect, there is a hitting set of size at most m−2. Conversely, when every point is in at most two blocks, write G for the graph whose vertices are blocks, with edges for nonempty intersections. Then the hitting-set number is m−nu(G), where nu is the maximum matching size. One direction uses one point for each matching edge and one for each unmatched block. For the other, assign each block to one point in a hitting set. Points with two assigned blocks define a matching; if there are r such points, the number of used points is m−r.

Therefore G has no pair of disjoint edges. Its non-isolated edges form a star or a triangle (possibly a single edge), or it has no edges. Indeed, once two adjacent edges ab and ac exist, any other edge must contain a or be bc; if bc exists no edge incident to an outside vertex is possible. In a star, all common points belong to its center block, so they remove at most h points from the count mh. In a triangle there are at most floor(3h/2) common points: no point belongs to all three blocks, each shared point consumes two of the 3h incidences. Thus the union has at least mh−floor(3h/2) points, equivalently (m−3)h+ceil(3h/2). Fewer than m=d+2 blocks cannot beat this threshold either: by the transversal criterion, at least d+1 are needed, and those must be disjoint when exactly d+1 are used.

For sharpness let h=2r or 2r+1. Make three blocks with disjoint pair intersections of sizes (r,r,r) for 2r, or (r+1,r,r) for 2r+1. Use one extra private point in the remaining short block in the odd case. Add m−3 pairwise disjoint h-sets avoiding the triangle. The hitting set number is m−1 and the count attains the bound. Unused ambient coordinates cause no problem.

## Small regression
Run `node check_near_minimum.mjs`: 48,188 families of distinct equal-size blocks on n≤7, comparing the transversal threshold with the structural exclusion and testing the predicted first feasible dimensions within the enumerated panels. An analytic proof plus a finite regression, not Lean or an OpenGoat submission.
