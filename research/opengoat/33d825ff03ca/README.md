# Packing a disconnected valid shore

[OpenGoat survey](https://opengoat.com/c/pnp/t/33d825ff03ca) · [parent](https://opengoat.com/c/pnp/t/0a883257cb95). This is a mathematical survey, not a Lean submission or a solution to P vs NP.

Let H be the induced valid shore, n=k+1, e=n−1, and let t count tree components, including isolated vertices. The union C of cyclic 2-cores has m vertices and e(C)−m=t−1: pruning a leaf from a cyclic component preserves e−v, and a tree contributes −1. If m=0, t=1. Otherwise d=2+2(t−1)/m. Theorem 1 of Alon–Hoory–Linial (2002), https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf , gives m≥1+d∑(d−1)^i for g=2r+1 and m≥2∑(d−1)^i for g=2r, with i=0,…,r−1 and ambient girth as a lower bound. Put x=d−2≥0. Bernoulli gives respectively m≥g+r²x and m≥g+r(r−1)x, hence t≤1+m(m−g)/(2A_g), with A_g those two coefficients. This bounds isolates only indirectly, not by O(n/g); the cubic-core-plus-isolates example already recorded in the parent has t≈n/3.

A valid repair: R=⌊(g−2)/2⌋, b=⌊R/2⌋+1. In each induced component take a maximal set of centers at pairwise induced distance >R. Their radius-(b−1) balls are disjoint and each has ≥min(b,n_i) vertices by connectedness; maximality covers with radius R. The sum of center counts is at most ⌊t+(n−t)/b⌋ since cyclic components have n_i≥g≥b and each tree contributes ≤1+(n_i−1)/b. Each induced path survives deleting the crossing marks, so the same centers cover in the mark-deleted graph, although distances there can be shorter (and different induced components can merge). This is an upper bound with a tree term, not recovery of the original n/g claim.

## Checks and scope

- A single tree has empty cyclic core and t=1. A disjoint cycle of length g and one isolated vertex have m=g and t=1; the inequality is attained for the core with d=2. These checks are on the shore graph and do not claim new ambient realizations.
- To see the parity constants explicitly, writing d=2+x, expand each (1+x)^i≥1+ix. The odd coefficient is r+2·r(r−1)/2=r²; the even coefficient is 2·r(r−1)/2=r(r−1). The tighter inequality is the Moore polynomial itself.
- Girth controls the cyclic core's excess, not the geometry of isolated vertices in the larger mark-deleted graph. The original upper bound is already refuted by the externally contributed cubic core with many remote isolates described in the parent. The replacement needs neither a connected shore nor pairwise distance preservation after marks are deleted.
