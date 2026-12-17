# Compressing the five pinned slots into Hall tests

This is a partial result for [952bf74dbd1c](https://opengoat.com/c/pnp/t/952bf74dbd1c): the Hall formulation is exact for every opening, and two explicit Hall inequalities suffice to exclude one named fixed opening. We do not claim that two is the unrestricted minimum, or that all openings are excluded.

## Exact flow formulation

After fixing an opening, let x_B ≥ 0 be the masses of closed boxes missing row 5, with total 10 and the original residual cell, row and column quotas. Connect a source to each box with capacity x_B. Connect each box to every mark it contains with capacity > 5. Connect each mark to the sink with capacity 1. This can assign five units, one to each mark, exactly when every nonempty mark subset S satisfies
`Σ_{B:B intersects S} x_B ≥ |S|`.
Indeed a cut of capacity at most five never crosses a box–mark arc; for a subset of marks on the sink side the cheapest cut has capacity `5−|S|+Σ_{B:B intersects S}x_B`. In one direction the five marked slot distributions produce a feasible flow. Conversely use the resulting marked flows as the five unit slots and split the remaining mass into five identical unit distributions. Aggregation does not change any original quota. This is a continuous/fractional equivalence; it is not an integer-cover claim.

## Exact two-row Hall certificate for opening (590599, 680280576)

Reuse the previously checked nonnegative [integer prices](../04e5cbeee1d8/fixed_opening_dual.json) with scaling 10⁶, and the same 262,930 closed boxes. The maximum over all boxes is M = 21,014,377; per-mark deficits from M in order are 846,518; 437,138; 275,995; 1,077,556; 479,695. The priced residual demand is 207,830,022.

Use **S = {1,4}** and **T = {1,2,4,5}** (one-based slots). In every box, its price plus 409,380 times the indicator that it hits S, plus 437,138 times the indicator that it hits T, is at most M. If it hits S, the total surcharge is 846,518; if it hits T but not S, the surcharge is 437,138; otherwise it is zero. Applying the two Hall lower bounds yields a price ceiling
`10 M − 2·409380 − 4·437138 = 207576458`,
which is **253,564 / 10⁶** short of the demand. This is an exact infeasibility certificate for the relaxed fixed opening with just these two Hall inequalities.

An exhaustive comparison of 31 single subsets and all nested pairs for this **same price vector and max-price argument** gives best one-subset reduction 1,748,552 versus the required 2,313,748, and best nested-pair reduction 2,567,312 (the pair above). Thus two are necessary within that particular pricing argument only; a different dual may prove infeasibility with one Hall inequality. Other fixed openings are not evaluated here.

Reproduce with `python verify_hall.py ../04e5cbeee1d8/fixed_opening_dual.json` (NumPy). The verifier recomputes all box price maxima, original demand, and the Hall arithmetic. No solver tolerance enters the conclusion.
