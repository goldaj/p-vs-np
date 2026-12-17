# Cauchy edit count: a normalized hypergeometric product gives 1/4

**Status:** written proof, not a Lean certificate for the improved constant. Scope: the rank range in [OpenGoat d08e6057a433](https://opengoat.com/c/pnp/t/d08e6057a433.json). The existing [OpenGoat-verified 1/24 theorem](https://opengoat.com/c/pnp/t/fa09e26dd1ed.json) remains separate. The normalized finite expression is classical: [Shokrollahi, Spielman and Stemann (1997), Lemma 2.1](https://cs-www.cs.yale.edu/homes/spielman/PAPERS/rigid.pdf#page=2) gives exactly this expression with their clean-square size set to r+1. The proof below derives it directly and extracts the sharp concrete 1/4 comparator in the stated intermediate rank range; neither expression nor asymptotic order is claimed as new. Compare [Lokam's survey, Theorem 2.5](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/lokam-book.pdf) for a related formulation normalized by r+1.

Let n≥2 and positive integer r satisfy r²≤n≤2^r; let s entries differ from the original Cauchy matrix in a completion of rank at most r. All Cauchy minors of size r+1 are nonsingular, so the edits meet every square of r+1 rows and r+1 columns. This is the only algebraic property used below.

Set t=r+1, and let d_j be the edit count in column j. A uniformly sampled t-subset of rows has at most r completely unchanged columns, since otherwise it contains an unchanged square of side t. For a fixed column the chance of being unchanged is choose(n-d_j,t)/choose(n,t). If d_j≤n-r its exact product is the product over k=0,...,r of (1-d_j/(n-k)), every factor at least (1-d_j/(n-r)); if d_j>n-r its chance is zero. Consequently,

    r >= sum_j choose(n-d_j,t)/choose(n,t)
      >= sum_j max(0,1-d_j/(n-r))^t
      >= n * max(0,1-s/[n(n-r)])^t.

The last step is Jensen for the positive-part power, a convex function of the column edit count. This gives the sharper finite inequality

    s >= n(n-r) * (1-(r/n)^(1/(r+1))).

The normalization retains the factor n-r rather than losing it in the weaker Kővári–Sós–Turán simplification that subtracts rn after the main term, as in some notes on this task.

Write u=log2(n/r)/(r+1), in [0,1] because n≤2^r. Concavity of 1−2^(-u) gives the chord lower bound u/2. For r≥3, r²≤n then yields

    s/[n² log2(n/r)/r] >= (1-r/n) * r/[2(r+1)]
                         >= (r-1)/[2(r+1)] >= 1/4.

If r=1, the only nontrivial n is 2; if r=2, n=4. In both cases edits in at least n-r distinct rows are required, giving the same 1/4 bound directly. The n=1 case with r=1 is vacuous (log factor zero). The constant 1/4 is optimal over the full stated nontrivial range: at n=2,r=1, all Cauchy entries are nonzero and changing the fourth entry from d to bc/a leaves a rank-one matrix; the unchanged original determinant is nonzero. The target normalization n² log2(n/r)/r there is 4. For a statement excluding n=2, no sharpness is claimed.

This does not prove a stronger asymptotic lower bound or separate P from NP.
