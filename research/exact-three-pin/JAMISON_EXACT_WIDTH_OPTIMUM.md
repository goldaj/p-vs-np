# The unconstrained exact-width optimum is a corollary of Jamison (1977)

**Classical result applied to CNF.** The minimum number of exact-width-k clauses on n Boolean variables with a unique satisfying assignment is **2^k+n−k−1** for every 1≤k≤n. In particular at width four the minimum is 19 for eight variables and **20 for nine variables**. This is not a new optimum theorem or an OpenGoat contribution. It closes the unconstrained search. It does not generally determine an optimum under an occurrence cap.

## Reduction and construction

Normalize the unique satisfying assignment to zero. A clause with k distinct variables forbids a coordinate affine flat of codimension k in F₂ⁿ. Every forbidden flat avoids zero, and their union is the punctured binary cube. [Jamison (1977), *Covering finite fields with cosets of subspaces*](https://doi.org/10.1016/0097-3165(77)90001-2) proves that a cover of this kind by even arbitrary affine codimension-k flats needs q^k−1+(n−k)(q−1) members over F_q. See the [explicit theorem statement in Bishnoi, Boyadzhiyska, Das and Mészáros](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/subspace-coverings-with-multiplicities/35FD9151D023FE344F47C9CBFB908410), §1.1. The coordinate subcase inherits the lower bound with q=2.

On the first k bits use one width-k clause to exclude each of the 2^k−1 nonzero assignments. For each further bit x, append the clause containing ¬x and any k−1 distinct positive old bits. The old bits are forced to zero and the appended clause forces x=0. This matching coordinate upper bound makes the lower bound exact for CNF. A nonzero target assignment follows by sign flips.

## Short binary proof using the excess cover

Here is a self-contained derivation of the same lower bound, a specialization of the restriction method for [divisible codes](https://arxiv.org/abs/1707.00650). For n=k the volume bound is immediate. Otherwise set D=2^(n−k), r=n−k−1, and m=2^k+t. On nonzero cube points place the integer excess multiplicity M(x)−1, where M counts covering cubes. This multiset has length L=t·2^(r+1)+1; every point is nonzero. Its weight w(u) on the set {x:u·x=1} is divisible by 2^r, since each affine cube contributes 0, D/2 or D there and the subtracted baseline has size 2^(n−1) for nonzero u. This statement includes repeated excess points.

Induct on r to show that a nonzero-point multiset of length t·2^(r+1)+1 with those divisibilities has t≥r. For r=0, positivity implies t≥0. For r>0, the average weight on u=1 over nonzero linear forms is strictly greater than L/2 (each column point is nonzero and the zero form is omitted). Some w(u) is at least (t+1)2^r. On H={u=0}, the residual multiset has length L′≡1 modulo 2^r and 0<L′≤(t−1)2^r+1. Its weights are divisible by 2^(r−1): for any extension v of a form on H, twice the restricted weight is w(v)+w(v+u)−w(u). Apply the induction to t′=(L′−1)/2^r, obtaining t−1≥t′≥r−1. Therefore m≥2^k+n−k−1.

## What remains independent

The [eight-variable witness](WidthFourEightOptimumWitness.lean) is still a valid Lean-checked cap-11 construction; the [cap-11 width-four family](WIDTH_FOUR_CAP_ELEVEN_EXTENSION.md) is now known to be clause-optimal for n≥7 by Jamison's theorem and does not establish that 11 is the smallest cap. Prior numerical and structural notes are kept as alternative checks, not as open unconstrained minima. Tight occurrence constraints and the proof/constructibility questions on OpenGoat remain separate.
