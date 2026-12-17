# Cubic moment threshold and Lean factor check

With r spare pieces and arbitrary m phase bins, raw moments through degree three suffice to detect a hole for r≤7. The first possible failure is r=8 in eight bins. This is a bounded exact partition argument, not an asymptotic characterization.

A fully covered profile has positive extras e_j=c_j−1 forming a partition of r after removing zeros. With h holes the occupied extras partition r+h. For fixed total pieces and bins, quadratic and cubic raw moment equality is equivalent to equality of A=sum binom(e_j+1,2), C=sum binom(e_j+1,3). Full coverage forces A≤binom(r+1,2); for a profile with holes A≥r+h, so only 1≤h≤r(r−1)/2 need be considered. The checker enumerates both partition lists without requiring a bound on the number of bins m. If signatures match, the minimum feasible m is the larger of the number of positive extras and the number of negative extras plus h; pad with occupied count-one bins. For r=1..7 there are no matches; at r=8 there are two deficient partitions passing the signature test and the smallest valid bin count is eight.

Independent of the bounded enumeration, `LoosePhaseMinimal.lean` locally verifies that two consecutive integer factors have a nonnegative product at any integer and vanish exactly at the two roots. It ran offline in the pinned judge image (exit 0; no sorryAx). Its SHA-256 is `88003201b3bb2eb9ca87d825c583dce38189c881e17be0a4934080fc932f6781`. This is a building block of the [general moment test](GENERAL_PHASE_MOMENTS.md), not a full formalization or official OpenGoat submission.

Run `node check-cubic-threshold.js` to reproduce the partition calculation.
