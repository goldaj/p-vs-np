# High-corank Cauchy edits: a lower bound of 2d+2

**Claim.** Let A be a legal n-by-n Cauchy matrix over the rationals, with pairs of distinct row and column parameters and all denominators nonzero. If d≥4, d≤n≤2d−2 and nullity(A+E)≥d, then E has at least 2d+2 nonzero entries. The same proof allows nonzero diagonal scaling and independent row/column permutations. This is a lower bound, not an attainability result, a Lean theorem, an OpenGoat verdict, or a literature novelty claim. For d=3 the singular-cycle argument does not apply; the previously documented n=4 rank-one case needs exactly seven edits.

## 1. Compression and the singleton test

Take q nonzero rows and p nonzero columns of E, and let X be the q-by-p support compression of E. Set B=(A^{-1})_{edited columns, edited rows}, a p-by-q diagonally scaled Cauchy matrix. The spaces ker(A+E) and ker(I_q+XB) are isomorphic. Indeed if J embeds the q edited rows, a vector w in the latter space gives v=−A^{-1}Jw and conversely. Every square minor of B is nonzero and rank(X)≥d. Since q≤2d−2, set h=q−d+1≤d−1.

Any d independent rows of X contain fewer than h singleton rows. Otherwise choose h of those singletons; they use distinct edited columns because the rows are independent. In I_q+XB keep these h rows and h columns disjoint from their identity coordinates (there are q−h=d−1 available). That submatrix is a nonsingular B minor times row scalars, contradicting rank(I_q+XB)≤h−1. Apply the same statement after transposition.

Write e for the edit count. The number of nonsingleton rows is at most e−q, so e≤2d−1 would force h singletons into any d independent rows. For e=2d, a row of degree at least three would also force h singletons; hence all edited rows have degree one or two, and every independent d-row set contains every degree-two row. At least one such row exists because q≤2d−2, so deleting it cannot leave rank≥d. It follows that rank(X)=d. Likewise for columns. For e=2d+1, the same count forbids a degree ≥4 or two triples on one shore. If there is a triple, every nonsingleton is present in any independent set of d rows on that shore; thus rank(X)=d. If neither shore has a triple, no independent d-set can omit two double rows on its shore. There are at least three double rows on each shore. Deleting any two loses at most two ranks, so rank(X)≤d+1. If this rank equals d+1, every double row and every double column is a coloop: otherwise delete it without rank loss, then delete a second double, preserving rank at least d.

## 2. The rank-d identity and triples

When rank(X)=d, ker(I_q+XB) lies in im X and must equal it by dimension. Thus X+XBX=0. If a singleton row i at edited column a and a singleton column j at edited row b are not adjacent, the (i,j) equation has X_ij=0 but (XBX)_ij=X_ia B_ab X_bj≠0. Any singleton row and singleton column must therefore be adjacent.

If q=d, full row rank gives XB=−I_q. A row of X with s<d entries cannot annihilate the other d−1 columns of B: choose s of those columns, giving a nonsingular square minor. Hence e≥d², impossible at e≤2d+1 and d≥4. Likewise p cannot be d. At e=2d both shores then have at least two singletons, which is impossible by adjacency. At e=2d+1 with a triple, a shore of q vertices has 2q−e+(number of triples) singletons. The triple shore has at least two; the other shore has at least one. Again adjacency is impossible.

## 3. The rank-d degree-two case at e=2d+1

The support components are paths and cycles. An odd path of length 2s−1 is square of rank s, an even path of length 2s has rank s, and a cycle of length 2s has rank s or s−1. These follow from the unique matching of a path, or from the two-term recurrence for a cycle. On the larger shore of an even path, the unique dependence involves all entries; in a singular cycle, the unique dependence on each shore involves all entries. An even path of length ≥4 therefore has a non-coloop double vertex on its larger shore, and a singular cycle has non-coloop doubles on both shores.

If o counts odd paths and c counts singular cycles, 2 rank(X)=e+o−2c. At rank d this gives o=2c−1, so a singular cycle exists. Two separate components with non-coloop doubles on the same shore would let us omit two doubles without losing any rank, forbidden by the singleton test. Thus there is exactly one singular cycle, no even path of length ≥4, and exactly one odd path. That odd path has a singleton on each shore. The adjacency rule forces it to be an isolated edge and prohibits any two-edge path elsewhere. A nonsingular cycle block D would then have to annihilate the nonzero Cauchy border column to the isolated edge by X+XBX=0, impossible. The only possible support is a 2d-cycle and an isolated edge.

Let u and v be the border column and row of B restricted to the cycle coordinates, and let X_C be the cycle block. The two cross-block equations imply X_C u=0 and v X_C=0. Set F=diag(v) X_C diag(u), so F has both row and column sums zero. Then F+FKF=0 for K=diag(u)^{-1} B_CC diag(v)^{-1}. Write B_ab=alpha_a beta_b/(x_a−y_b) and use x0,y0 for the isolated poles. Up to a common nonzero factor, K_ab=(x_a−y0)(x0−y_b)/(x_a−y_b).

Fix a cycle row i of F whose two columns have poles x_a,x_a′. Their coefficients are opposite. For each column j not incident to row i, the off-support equation (FKF)_ij=0 says H(y_b)=H(y_b′) for its two row neighbors, with
```
H(y) = (y−y0)(x0−y) / ((x_a−y)(x_a′−y)).
```
This follows by subtracting the two K rows and cancelling x_a′−x_a. Collapse every column vertex of the cycle to an edge joining its two row vertices. Deleting the two edges through row i leaves a path on d−1 distinct row poles. H is constant at all of them. Since d≥4, the numerator minus that constant times the denominator is a degree-at-most-two polynomial with at least three roots. It must vanish identically, impossible because its two numerator roots are the isolated poles, distinct from both denominator roots.

## 4. The rank-(d+1) degree-two case at e=2d+1

Every double row and column is a coloop. Thus there are no singular cycles or even paths of length ≥4 and the rank count gives exactly one odd path. Let b count the two-edge paths centered at a column. Then q=rank(X)+b, hence rank(I_q+XB)≤b+1. For each such path a nontrivial combination of its two singleton rows cancels XB, leaving a nonzero vector supported on the two singleton identity coordinates. These b disjoint vectors are independent. Projecting the row space to the coordinates of the double rows leaves rank at most one. Two singleton rows using distinct edited columns would induce a nonsingular two-by-two B minor there, since there are at least three double rows. The odd path already has a singleton row in a column unused by any separate two-edge path, so b=0. Transpose to rule out row-centered two-edge paths.

Now X is invertible, q=p=d+1, and rank(B+X^{-1})≤1. Two nontrivial blocks would expose an unchanged off-block two-by-two B minor, impossible. A single odd path without cycles has length 2d+1 and its block is bidiagonal triangular after ordering; its inverse has an all-zero two-by-two corner, likewise impossible. Otherwise there is one nonsingular cycle on d-by-d coordinates and the odd path is an isolated edge. The rank-one reduction in [the one-border inverse lemma](CAUCHY_ONE_BORDER_INVERSE.md) shows that the cycle block can have at most one zero in each row. Since it has two nonzero entries in each of d≥4 columns, this is impossible.

Together all e≤2d+1 are excluded. The constant 2d+2 is specific to the stated high-corank regime, and the proof does not use a private-prime hypothesis.
