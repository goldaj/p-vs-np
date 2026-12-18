# Uniform XOR of disjoint ANDs: a no-adaptive-subset theorem

For a fixed prefix, describe each unresolved AND by its number t of remaining unread bits, all bits seen in that block being 1. Conditional remaining bits are independent and uniform. A completely evaluated contribution may flip the preferred label but plays no further role. Write b(t)=1−2^(1−t) for its absolute bias, and μ(t)=2−2^(1−t)=1+b(t) for its exact expected query cost (stop at the first zero).

**Theorem.** For any nonnegative query price λ and any multiset of unresolved lengths, a policy optimizing prediction advantage minus λ times mean query cost can choose an upfront subset of blocks, fully evaluate those, and take majority over the remaining blocks. The subset choice need not be updated after a partially observed block. This holds for arbitrary mixtures of lengths.

## Proof by the first query

Induct on the total remaining length. Stopping corresponds to the empty subset. A length-one query resolves its block on either answer, so both branches can choose the same optimal other subset (a known parity flip is immaterial). For length t≥2, let the zero branch choose an optimal subset J₀ of other blocks, of advantage x and mean cost C₀. If the one branch fully evaluates the shortened block, it can also choose J₀ among the other blocks: the shortened block adds an independent expected cost μ(t−1), but no remaining bias. Then probing and that continuation have the same payoff as evaluating J₀ plus the original t block, since μ(t)=1+μ(t−1)/2.

Otherwise the one branch leaves the shortened block unread and evaluates some J₁ of other blocks, with base advantage y and cost C₁ before multiplying by the shortened block bias. Set B=b(t−1), b=b(t)=(1+B)/2, and μ=μ(t). The probing policy has payoff
```
P = (x - λ C₀ + B y - λ C₁)/2 - λ .
```
Two upfront policies are L=b y−λ C₁ (evaluate J₁ and leave the t block alone), and F=x−λ(C₀+μ) (evaluate J₀ and the t block). They satisfy
```
L + F - 2P = (b-B)y + λ(2-μ) ≥ 0.
```
Thus at least one upfront policy matches or beats the probe. This completes induction; randomizing a move cannot improve this linear objective.

## Homogeneous consequence

For n blocks of common width w, a subset of k fully evaluated blocks gives advantage b(w)^(n−k)/2 and mean cost k μ(w). Its Lagrangian payoff is convex in k (for w=1, use b(1)=0 and treat k=n separately). Hence the maximum is at k=0 or k=n. The exact mean-cost frontier at requested advantage δ is zero up to δ₀=b(w)^n/2, then n μ(w)(δ−δ₀)/(1/2−δ₀). Mix majority/no-query and complete evaluation to attain it. The width-two case is the [inner-product frontier](README.md).

The exact DP regression tested more than 1.3 million mixed-state/price instances against the subset formula; the induction, not finite tests, proves the statement. This is a uniform input, distributional average-query result. No Lean certificate or OpenGoat acceptance. It does not bound FBDD size or arbitrary circuits.
