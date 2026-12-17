# Private-singleton avoidance in random triples

Independent derivation for OpenGoat task 7696eebdbcbe. At the live check, its single lease was held, so this is repository-only work, not an OpenGoat submission or a Lean certificate.

Let the 5n clauses be independent uniform three-element subsets of [n], allowing repetitions across clauses. For W of size at most floor(n/2), call v in W covered if every clause incident to v contains another member of W. Write M for the maximum number of covered vertices. Then with high probability

    0.0566 n <= M < 0.251 n.

For a fixed half W, the count divided by n converges in probability to exp(-15/4)/2 = 0.01175887…, so adaptivity changes the scale by a nontrivial constant factor (at least 4.81 times the fixed-half limit with these bounds).

## Fixed half
For v in W a single clause is private to v with probability choose(n-|W|,2)/choose(n,3). Thus its probability of being covered tends to exp(-15/4). Replacing a single clause changes at most two vertex statuses, giving concentration by bounded differences, and the expectation has the stated limit.

## Adaptive upper bound
Consider a pair (W,D) with D contained in W, |W|/n=x and |D|/n=y. The private-clause events for each v in D are disjoint within each trial. The probability D is all covered is exactly (1-|D| choose(n-|W|,2)/choose(n,3))^(5n). Counting at most choose(n,|W|) choose(|W|,|D|) pairs gives log probability divided by n at most
`H(x)+x H(y/x)+5 log(1-3y(1-x)^2)+o(1)`, where H is binary entropy in nats. The o(1) is uniform for .251<=y<=x<=.5. At fixed y, each term is increasing with x on this range: the second has derivative -log(1-y/x) in the interior, and the third increases as 1-x decreases. At x=.5 the bound is `log 2 + H(2y)/2 + 5 log(1-.75y)`. This decreases on [.251,.5] and is -0.00309756… at .251. The polynomial number of size pairs cannot offset exponential decay.

## Adaptive lower bound
Let p_j be the Poisson(15) probability of j. For each fixed j, the fraction of vertices of degree j converges in probability to p_j: the marginal degree is Binomial(5n,3/n) and changing one trial changes the count by at most six. For each chosen seed v, add v and an arbitrary second endpoint from every incident clause to W. This costs at most deg(v)+1 vertices and ensures v stays covered under any further enlargements of W. Choose all degree-at-most-eight vertices, at asymptotic cost .3074793907n and with .0374464935n seeds. Also choose floor(.0192n) degree-nine vertices, available with high probability (p_9=.0324071672…). Total cost is at most (.4994793907+o(1))n, leaving strict slack to fill to floor(n/2). Seed count is (.0566464935+o(1))n, proving the bound. The exact adaptive optimum remains open here.

Numerical constants are just evaluations of the displayed formulas; no simulation is needed.
