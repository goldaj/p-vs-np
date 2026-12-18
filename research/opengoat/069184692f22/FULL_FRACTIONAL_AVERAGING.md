# Every anchored AG25 profile has a full fractional cover

This strengthens the [row-and-column result](MARGINAL_RELAXATION.md) for [task 069184692f22](https://opengoat.com/c/pnp/t/069184692f22). It is an analytic proof about the relaxation, not the requested integral cover, a Lean certificate, or an OpenGoat submission.

Fix any closed 8-by-5 anchor R0. It covers 40 cells. Any of the six residual profiles leaves 640 units of total rectangle area. For each area a, let C_a be the set of all closed rectangles of area a, and n_a the required multiplicity among the remaining slots. Distribute weight n_a uniformly over C_a excluding R0, putting weight 1 on R0. When n_a=0 do nothing. The total weight of each area is now exactly the prescribed multiplicity (including the anchor). From the [exact census](AREA_PROFILES.md), each used class has more than enough members for this to respect even aggregate per-rectangle upper bound 1. This also supplies a slotwise witness: use the same uniform distribution for each remaining slot of the same area.

Every allowed cell is in exactly |C_a|·a/600 rectangles of C_a: the affine group preserves rectangle area and acts transitively on the 600 allowed point-line pairs, so double-count incidences. If e is outside R0, deleting R0 removes none of the rectangles covering e, while it weakly increases the weight of the surviving rectangles. The residual coverage of e is therefore at least

    sum_a n_a a/600 = 640/600 = 16/15.

Cells inside R0 already have coverage one from its fixed weight. Thus all individual cover inequalities hold for **all six anchor orbits and all six profiles**. This uniform construction makes the per-cell LP scan unnecessary for this relaxation. It does not show integral feasibility.

The same argument permits additional fixed rectangles whenever the total residual slot area is still at least 600 and each remaining area class is nonempty after excluding fixed rectangles. In particular with two area-40 slots fixed, the remaining area is 600, and plain fractional cell coverage continues to be feasible. To rule out an integral profile, an LP-based proof must add stronger constraints or condition on enough fixed area that this sufficient averaging argument no longer applies. Below 600 this proof no longer guarantees feasibility; it is not itself a proof of infeasibility.
