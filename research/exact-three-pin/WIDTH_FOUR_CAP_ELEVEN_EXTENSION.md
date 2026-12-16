# Width four: cap 11 with n+11 clauses for all n≥7

**Cardinality is settled:** by [Jamison's theorem](JAMISON_EXACT_WIDTH_OPTIMUM.md), n+11 is optimal without a cap and hence also within cap 11 attained here. The smallest possible occurrence cap remains a separate question.

The [split-ready seven-variable seed](WidthFourCapElevenSplit.lean) has 18 exact-width-four clauses, occurrence degrees (11,10,10,9,11,10,11), and one satisfying assignment (all zeros). Lean 4.36 verifies the finite seed with kernel `decide`, including presence of the pivot forbidden pattern (60,16), using only `propext`.

Use the same [shared-list split induction](WIDTH_FOUR_CAP_TWELVE.md) and [Boolean projection check](ClauseSplit.lean): starting from pivot ¬x₄∨x₂∨x₃∨x₅, take x₂ and x₃ as the two shared positive variables in that order. Their degrees are 10 and 9 and gain at most one and two, respectively; every freshly introduced bit begins at degree two and can gain at most two. So the cap of 11 holds for every n≥7, with exactly n+11 clauses and one satisfying assignment. The family induction is analytic, not separately formalized in Lean.

The [bounded exact seed search](search_cap11_split_n7.py) used a feasible incumbent from HiGHS and checked the point and degree conditions using integer arithmetic, independently of the Lean checker. The [seven-variable lower bound](WIDTH_FOUR_SEVEN_OPTIMUM.md) makes the seed optimal at n=7. We do not claim n+11 is optimal for n>7 or that the cap is best at larger n. No OpenGoat submission.
