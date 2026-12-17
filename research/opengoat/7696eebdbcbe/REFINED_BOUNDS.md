# Refined bounds for adaptive protection: 8.49% to 24.99%

With high probability the maximal protected fraction lies between 0.0849 and 0.2499 in the random 5n-triple model (up to integer rounding). Neither number is the exact optimum. The fixed-half limit remains exp(-3.75)/2. This is GitHub-only, not a Lean certificate or a submission; the linked task was held by another contributor on the last read.

## Lower: unseeded vertices protected for free

Take the Poissonized instance of GREEDY_RANDOM_PROJECTION.md with mean 5.001n. The fixed .075n seeds are protected by a half-set W constructed using only the exactly-one-seed triples. Conditional on that part, W is fixed, including any deterministic fill to half. All triples with zero seeds remain independent Poisson categories. For any v in W outside D a private triple has zero seeds and is among choose(n-|W|,2) triples. These categories are disjoint for different v. Thus their indicators of protection are conditionally iid Bernoulli with parameter exp(-5.001n choose(n-|W|,2)/choose(n,3)), tending to exp(-3.75075). Concentration therefore adds protected mass (.5-.075)exp(-3.75075) to .075, for .08498754… in total. The same monotone coupling applies on replacing the super-instance by the first 5n triples.

## Upper: use the exact protected set

Complete W to a half by monotonicity. For fixed W and D⊆W of density y, let q=choose(n-|W|,2)/choose(n,3) and p0=1-|W|q. The probability that D is exactly the protected set is (5n)! times the coefficient of z^(5n) in exp(p0 z)(exp(q z)-1)^(|W|-|D|). This is the multinomial series: D's private categories have zero occurrences, all W\D categories require at least one, and p0 is unrestricted. Since all coefficients are nonnegative, evaluating the series at z=6.14n and dividing by z^(5n) bounds that coefficient.

Stirling and the choices of W and D give a uniform asymptotic upper exponent at density y in [.2499,.5]:

`ln 2 + H(2y)/2 + 5 ln 5 - 5 - 5 ln 6.14 + .625*6.14 + (.5-y) ln(expm1(.75*6.14))`.

At .2499 this is approximately -0.00051694. It decreases on [.2499,.5] because its derivative is log((1-2y)/(2y)) minus log(expm1(.75*6.14)). Union over the O(n) possible sizes retains exponentially small probability. This uses exactly protected sets, unlike a union bound over arbitrary protected subsets.
