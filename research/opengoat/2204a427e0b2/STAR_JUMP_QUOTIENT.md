# A lattice quotient for cut rank on a star shore

Let one local shore be an exact d-edge star, with no cross-skew entries, and compare the normalized phase matrix at fixed supports over odd fields. Rotate the center first and use d+1 cyclic gaps as in the [small-mask theorem](SEVEN_MASK_SHORE_GENERAL.md). The graph G on gaps records the inter-gap edge types in the other shore; include empty gaps as isolated vertices. Let c be its number of components.

For each projected supported opposite mask, write its d-bit phase label as v. Remove the empty row and column of the normalized ±1 matrix after using the empty pair as a unit pivot. The remainder is −2 times the matrix of binary v columns. Let Δv be the signed consecutive jumps of (0,v,0), using d+1 integer coordinates; their total is zero. Let J(v) be their sum within each of the c−1 components not containing the final gap.

**Rank formula over every odd field F:**
```
rank_F(flattening) = 1 + (d+1−c) + rank_F([ J(v)/2 : v supported ]).
```

Consecutive differences (with the last determined by the others) are an integral coordinate change. The supported edge columns become oriented incidence columns. A spanning forest of G is realized by supported two-element masks and has d+1−c independent columns. Its integer span is precisely the lattice of jumps with sum zero on every component: move jumps along each tree to its root, using one incidence column per move; the component totals guarantee the root remainders vanish. The quotient spanned by the remaining jump sums is free and the map J is onto (assign a unit at one vertex of the desired component and subtract it at the final gap). In particular there is no torsion loss when applying the decomposition over an odd field. Finally every supported charge is a binary sum of edge charges, hence its jump sum on each component is even. Factoring out 2 does not change rank in an odd field. This also reduces odd-primary Smith factors to the smaller jump matrix.

If c=2 this is one row. An odd prime can lower the rank precisely if the quotient row is nonzero over the rationals and that prime divides the gcd of all its nonzero half-jump sums. With d≤10, each whole jump sum is even and has absolute size at most ceil(d/2)≤5, so every nonzero half-sum is ±1 or ±2; the rank is stable. This is a fixed-support criterion, not a theorem that every star is stable at arbitrary leaf count.

As a finite cross-check, for d=7 take one right wire per gap and all five-edge forests on eight labeled vertices. Each supported right mask has a unique perfect matching, so enumerating matchings gives exact support in every odd field for unit supported coefficients. Among 76,608 forests the quotient ranks 0,1,2 occur 46,676, 26,896, and 3,036 times; no gcd of its nonzero maximal minors had an odd prime factor. This is only this fixture, not an exclusion for general right shores. No Lean check or new OpenGoat submission.
