# Exact width four on eight variables: the minimum is 19 clauses

**Result.** A CNF on eight Boolean variables, with exactly four distinct variables in each non-tautological clause and zero as its sole satisfying assignment, requires at least 19 clauses. A 19-clause witness with maximum variable occurrence 11 exists. The upper witness was checked in Lean 4.36 on all 256 assignments. The lower bound combines an analytic argument with the earlier exact finite certificates; it is not formalized in Lean and has not been submitted to OpenGoat.

## Reductions and the two final cases

Suppose there were 18 clauses. A smaller formula could be padded to this size by repeating clauses without changing its satisfying assignments, and our argument also covers repeated clauses. Let M count their falsifying four-dimensional coordinate cubes. Set f=M−1, so f(0)=−1, f≥0 off zero, and the sum of f over the domain is 18×16−256=32. If A is the support of f modulo two, then 0 belongs to A. Write f=1_A+2(g−δ₀) with nonnegative integral g, g(0)=0, and total mass (34−|A|)/2. The parity indicator is in binary RM(4,8) because each cube indicator has degree four. Its nonzero minimum weight is 16 and its weights below 32 are 16, 24, 28 and 30 by the [Kasami–Tokura theorem](https://doi.org/10.1109/TIT.1970.1054545). The integral mass condition additionally gives |A| even and at most 34. Weight 16 is excluded by the [exact integer certificate bank and verifier](WIDTH_FOUR_EIGHT_PARITY_BRANCH.md); weights 24, 28 and 30 are excluded by [the preceding normal-form arguments](WIDTH_FOUR_EIGHT_LOW_WEIGHT_BRANCHES.md).

For a nonzero binary linear form ℓ, let H− be its level 1 and H+ its level 0. Each falsifying cube meets H− in 0, 8 or 16 points, so the sum of f on H− is divisible by 8 (|H−|=128). Restricting the Boolean polynomial 1_A to either affine hyperplane gives an RM(4,7) word, whose minimum nonzero weight is 8 and whose next possible weight is 12. In particular neither restriction has weight 2, 6 or 10. The restriction to H+ contains zero.

- **Weight 34.** Here g=0. The number |A∩H−| is a multiple of 8. Values 24 and 32 are impossible because they leave 10 and 2 respectively on H+. Therefore |A∩H−|≤16. Summing over the 255 nonzero forms counts each of the 33 nonzero points in A exactly 128 times, so 4,224≤4,080, a contradiction.
- **Weight 32.** Here g=δᵧ for some nonzero y. Use only the 128 forms with ℓ(y)=1. Then |A∩H−|+2 is divisible by 8. Among 6, 14, 22 and 30 only 14 is possible: 6 is below the positive minimum, while 22 and 30 leave 10 and 2 on H+. Hence the sum of |A∩H−| over the 128 forms must be 1,792. But each point other than 0 and y contributes exactly 64, and y contributes 128 if present. The sum is 1,984 if y is absent from A or 2,048 if it is present, a contradiction.

Thus every possible parity weight at 18 is excluded. The hyperplane argument uses every binary linear form, not just coordinate slices; no search timeout is used as evidence.

## Witness and verification status

The explicit [Lean witness](WidthFourEightOptimumWitness.lean) is obtained from the seven-variable split-ready construction by replacing the clause ¬x₄ ∨ x₂ ∨ x₃ ∨ x₅ with (¬x₄ ∨ x₂ ∨ x₃ ∨ z) and (¬z ∨ x₂ ∨ x₃ ∨ x₅). With variables indexed 0–7 its occurrence profile is (11,10,11,10,11,10,11,2). The Lean theorem checks 19 clauses, width four, the complete truth table, and the occurrence profile; `#print axioms` lists only `propext`. This is a finite pinning result, not a result resolving P versus NP.
