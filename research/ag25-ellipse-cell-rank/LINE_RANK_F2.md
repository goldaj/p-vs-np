# Full fixed-line rank in characteristic two

Fix an affine line y=0 over an odd finite field F_q. For each affine ellipse disjoint from that line, form its indicator row on the q(q−1) points not on the line. The F₂ rank of this local matrix is exactly **q(q−1)−2**. The entire nullspace on these columns is spanned by the indicators of square and nonsquare y. This is stronger than the [classification among weights constant in x](LOCAL_CONSTRAINTS.md) and says nothing about the rank when all lines are included simultaneously.

## Proof

Let V be the F₂ row span. Write P for the sum of all q horizontal translations acting on indicators. On each horizontal fiber P sends a vector to its coordinate sum times the all-ones vector. In particular P fixes vectors constant on a fiber since q is odd. For nonzero y₀ let S be the sum of all q maps x→x+s(y−y₀). Each such shear preserves y=0 and takes ellipses to ellipses, so S and P preserve V. On the y₀ fiber, S is the identity; on any other fiber it is P because s(y−y₀) ranges over F_q. Thus (I+P)S maps V into its vectors supported on the y₀ fiber, projecting the original y₀ row plus its parity times the all-ones vector.

For q≥5, an ellipse external to y=0 is tangent at any chosen nonzero y₀: pair that level with another element of its square class as in the earlier classification. Its y₀ row is a singleton. Horizontal translates then give e_x+1 for each x; their sums e_x+e_z span the even subspace of the fiber. For q=3 there is a disjoint ellipse (e.g. 2x²+2y²=1), and it has two points in each nonzero fiber; translates of either pair again span the even subspace. This proves V contains the kernel of the map taking the q−1 fiber parities, of dimension (q−1)². Its image has dimension q−3 by the exact earlier characterization of tangent pairs. Adding yields q(q−1)−2, and the two independent class indicators are in the nullspace.

## Regression

Exact binary elimination on shear and horizontal-translation orbits of one realizing ellipse per admissible tangent pair gives the following local ranks. For q=3 use the displayed ellipse. To reproduce, choose h=(u+v)/2 and c=((u−v)/2)⁻² for each distinct nonzero pair of equal character; choose any a with χ(−c/a)=−1; take all q² transforms of the point set of ax²+c(y−h)²=1 by x→x+t+sy. Add each transformed mask to a binary echelon basis.

| q | admissible nonzero tangent pairs | exact rank |
|---:|---:|---:|
| 3 | 0 | 4 |
| 5 | 2 | 18 |
| 7 | 6 | 40 |
| 11 | 20 | 108 |
| 13 | 30 | 154 |
| 17 | 56 | 270 |
| 19 | 72 | 340 |

Analytic proof and finite computation, not a Lean certificate, OpenGoat submission, or cover-size result.
