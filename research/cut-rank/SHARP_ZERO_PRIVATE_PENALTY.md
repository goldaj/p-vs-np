# A stronger zero-private penalty in the sharp crossing bound

Under the hypotheses and notation of the [sharp fixed-matrix charge](SHARP_SUBCUBIC_CROSSING_BOUND.md), one has **4E + 3t + z₀ ≤ 21r**, where z₀ counts unsaturated q rows with zero private highs in the selected row basis. The leading constant remains sharp. This is a written graph argument and an algebraic combination, not a platform submission.

In an f₂ escape, a clean unprotected vertex V matched to a protected vertex P has a clean twin S with the same two good private neighbors A,B. The only q–q high at S joins a zero-private vertex Z. Each escape determines a distinct incidence ZS. We claim one such incidence per Z at most.

The third row of ZS cannot select S in its basis expression: it must select A,B, exposing their singletons, then select V to cancel the two remaining private highs, then select P to cancel V's q–q high. A good private neighbor of P is distinct from A,B, whose q endpoints are exactly S,V. This extra high either survives or forces another singleton, in either case costing a fourth entry in addition to ZS and the two earlier singletons. Therefore the third row must select Z rather than S. If another edge ZS′ is charged, it must then select S′ to cancel the high of that edge. The identical argument for S′, its two good rows, and its own V′,P′ again forces a fourth distinct entry, with ZS serving as the designated first entry. This proves f₂ ≤ z₀.

As before, 2f₁ + 2z₀ ≤ S₁; together these now give **f₁ + f₂ ≤ S₁/2**. The clean-edge counts yield
`g₁ − M₀ − D + z₀ − J ≤ M₀ + S₁/2`.
Using M₀ ≤ S₅ and J ≤ S₁ gives
`g₁ ≤ D + 2S₅ + 3S₁/2 − z₀`,
rather than a plus sign before z₀. Substitute the definitions to obtain
`4g + 7x + 8y ≤ 21q + q₀ − 2z₀`.
Adding `x + q₀ + 2z₀ ≤ 3q` shows `g + 2x + 2y + z₀ ≤ 6q`. Add the same remaining charge inequalities as in the sharp bound to obtain **4E + 3t + z₀ ≤ 21r**.

There is no new leading coefficient or claim about unrelated cuts or P vs NP itself. The improvement is a defect penalty for this basis-dependent structural feature.
