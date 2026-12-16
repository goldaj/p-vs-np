# Filters for a 19-clause width-four pin on nine variables

**Resolved by a classical theorem:** [Jamison's 1977 bound](JAMISON_EXACT_WIDTH_OPTIMUM.md) gives the unconstrained optimum 20. The prior 19–20 discussion and filters below are preserved as historical checks, not an open interval.

The [small-excess lower bound](REED_MULLER_FOUR_EXTRA_VARIABLES.md) and [width-four construction](WIDTH_FOUR_CAP_ELEVEN_EXTENSION.md) give 19–20 clauses at nine variables. The following conditions exclude some candidates at 19; they do not choose between 19 and 20.

## Clause elimination and sign counts

Consider any exact-width-k CNF with a unique satisfying assignment on n>k variables. If some variable occurs at most once in one polarity, there is an exact-width-k formula on n−1 variables with at most m−1 clauses and a unique satisfying assignment.

For a pure variable, existential projection deletes all its clauses, which are nonempty because a uniquely pinned variable must occur. Otherwise the unique minority-polarity clause has a residual A of length k−1. Davis–Putnam elimination gives d−1 resolvents, each containing A, where d is the total number of occurrences. Tautologies are dropped. Replace any resolvent with length ≥k by a width-k subclause retaining a literal true on the unique projected assignment. This is a strengthening and retains the assignment. A shorter non-tautological resolvent necessarily equals A, since both residuals have k−1 distinct variables. If this happens it makes all other resolvents redundant. Replace A by A∨z and A∨¬z for any remaining variable absent from A; n−1≥k guarantees one exists. If d≥3, this needs no more than d−1 clauses. If d=2 and the sole resolvent is short, the original pair simplifies to A independently of the eliminated variable, contradictory to unique pinning.

Therefore a 19-clause pin on nine variables must use **each variable at least twice in each polarity**, because eight variables at width four already need 19 clauses. A variable with exactly two occurrences of each polarity must further have four distinct, inclusion-incomparable, non-tautological resolvents of length ≥4. A tautology or a redundant long resolvent leaves at most three replacements, saving one clause. A short resolvent A dominates its row and column in the 2×2 resolution square; pad A with two clauses and retain at most one other long resolvent. If there are two distinct short resolvents, both polarities have the same residual pair, making the eliminated bit free for any satisfying assignment. Thus this too is impossible.

## Minimum parity support

Let M count the falsifying four-cubes of a hypothetical 19-clause formula, f=M−1, and A the parity support of f. As before, f=1_A+2(g−δ₀) with nonnegative integral g on nonzero vectors. Write N=512,D=32. Since sum f=19·32−512=96, the parity support has size at most 98. The exact [RM(4,9) spectrum](https://arxiv.org/abs/2301.13497) leaves weights 32, 48, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92 and 96.

Weight 32 would make A a linear 32-point flat and give g total mass 33. A nonzero binary linear form ℓ has |A∩{ℓ=1}|=0 or 16. The sum of f over that hyperplane is a multiple of 16: each falsifying cube meets it in 0,16 or 32 points. Thus the number of g atoms meeting the hyperplane is a multiple of eight. Viewing g as a multiset of nonzero generator columns gives an **8-divisible binary linear code of effective length 33**, with repeated columns allowed. [Kiermaier–Kurz, Theorem 1](https://arxiv.org/abs/1707.00650) rules this out: 33 is not a nonnegative combination of 15,14,12,8 (the odd generator 15 would leave 18). All other listed weights remain to be examined.

Both filters are mathematical arguments, not exhaustive search certificates or Lean theorems. Neither is an OpenGoat submission.
