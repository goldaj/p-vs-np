# One quadric on an odd finite-field torus

A nonempty zero set of one degree-at-most-two polynomial can lie wholly in (F_q*)^m in odd characteristic if and only if m≤3. We also classify the nonempty three-dimensional pieces and count their covers in three small fields.

## Dimension bound

Write f(x)=x^T A x+ell(x)+c with A symmetric. Each coordinate hyperplane restriction must be rootless. Any affine quadratic whose quadratic part has rank at least two over an odd finite field has a root: diagonalize, fix the other coordinates, complete squares along two nondegenerate directions, and solve a u²+b v²=d. The two sets of scaled square values have size (q+1)/2 apiece, so meet after shifting. Hence every principal deletion of A has rank at most one.

If m≥4, all principal minors of orders two and three therefore vanish. If all diagonals vanish, the order-two minors imply A=0. Otherwise pivot at a nonzero diagonal entry: the Schur complement has zero diagonal by the order-two minors and zero off-diagonal by the order-three minors (those two-by-two Schur determinants are negatives of squares). Thus A has rank at most one. A rank-zero affine function has no confined nonempty zero set since a full level hyperplane meets a coordinate hyperplane. In rank one write the quadratic part as a scalar times u(x)^2. If ell and u are independent, keep two coordinates witnessing independence and set a third to zero; then (u,ell) is surjective, so the restriction has a root. If dependent, f is a univariate function of u and its nonempty zero set contains a full level hyperplane, again intersecting the boundary. The argument for rank zero and rank one applies already when m≥3.

## Classification for m=3

The only remaining possible rank is three: all principal two-by-two minors vanish, so pivoting at a nonzero diagonal entry gives a symmetric two-by-two Schur complement with zero diagonal, of rank zero or two. In rank three no diagonal entry vanishes (otherwise all entries in its row vanish). All diagonal entries have the same square class by the two-by-two minors. Divide the polynomial by one diagonal entry and rescale individual variables to make all diagonals 1. Its off-diagonal signs are ±1 and have product −1 (product +1 would give rank one), so coordinate sign flips give the quadratic form (x+y+z)^2−4yz. For a coordinate-plane restriction, the linear term must annihilate the radical of that rank-one form, or varying along the radical produces a root. The resulting three pair relations on the three linear coefficients have inconsistent product of signs, forcing ell=0. Rootlessness then requires that the negative constant be a nonsquare. Every nonsquare is a square multiple of any fixed nonsquare a, allowing one final common rescaling.

Consequently up to coordinate dilations and scaling the equation, the allowable polynomial is
`(x+y+z)^2 - 4yz - a`, for a fixed nonsquare a. All three coordinate-plane restrictions are squares minus a. For each t=x+y+z and nonzero y, set z=(t²−a)/(4y), x=t−y−z. These are all the zeros, so each piece has q(q−1) points. The dilations cover every torus point by transitivity; m<3 follows by fixing unused coordinates of a support point.

## Exact cover counts

The [integer checker](one_quadric_cover.cpp) evaluates all coordinate dilations, deduplicates their supports, and starts with the undilated piece by transitivity of coordinate translations on pieces. To branch it selects a currently uncovered point with the fewest permitted sets, then branches over its incident sets. A subsequent sibling forbids the earlier chosen incident candidates to avoid duplicate branches. It prunes only if the largest remaining individual coverage gains cannot sum to the residual number of points.

| Field | Distinct supports | Number of points per piece | Minimum pieces |
|---|---:|---:|---:|
| F3 | 4 | 6 | 2 |
| F5 | 32 | 20 | 5 |
| F7 | 108 | 42 | 9 |

Reproduce with `g++ -O3 -std=c++17 one_quadric_cover.cpp -o check && ./check`. The output gives explicit dilation tuples and search node counts. At F7, budgets 6, 7 and 8 exhaust 304, 11,855 and 529,329 recursive states respectively; the nine-piece witness is checked by reaching full coverage. This is a finite integer computation plus the displayed field-theoretic classification, not a Lean theorem and not an OpenGoat submission.
