# One negated wire: the grey components and a tractable threshold gap

Partial result for [OpenGoat d0e2321107a5](https://opengoat.com/c/pnp/t/d0e2321107a5). The unrestricted polynomial bound is not established. The arguments below are written proofs, not Lean certificates.

## Exact decomposition

Fix monotone A ≤ B. Write G={x:B(x)=1,A(x)=0}, with edges between cube neighbours in G. The set G is order convex: if x,z are in G and x ≤ y ≤ z, then B(y)=1 and A(y)=0. Thus comparable vertices in G are joined by a chain of cube edges, and different components have no comparable vertices.

For monotone U, F=A OR (B AND NOT U) is monotone if and only if U is constant on every component of G. Necessity follows because across an upward edge, U cannot decrease and F=NOT U on G cannot decrease. Sufficiency follows because for any x≤y in G both belong to the same component, and for pairs with an endpoint outside G the zero below B and the one above A already enforce monotonicity.

Every assignment of component labels is realizable: choose U to be the indicator of the upward closure of those components labelled one for U. No other component intersects this upward closure, since that would produce a comparable pair. Hence exactly 2^c monotone outputs occur for fixed A,B and varying monotone U, where c is the number of grey components. The maximal possible c is the central binomial coefficient: one representative per component is an antichain, and equality is obtained with G a whole middle layer. This counts functions when U is unrestricted, not functions with a small U circuit or a monotone circuit lower bound.

Equivalently, a monotone output F has the unique monotone partner H agreeing outside G and opposite on G. They satisfy F AND H=A and F OR H=B. Conversely, for any ordered pair F,H of monotone functions these meet and join define A,B and give one of the outputs counted above. This bijection explains why the total number of output choices over comparable A,B is the square of the number of monotone functions. [Exhaustive truth-table check](check.py): for m=4 it checks 7,581 comparable pairs and 28,224 output choices at 168 monotone functions.

## Symmetric and integer-weighted single-layer gaps

If A,B are symmetric monotone, G is an interval of Hamming layers. Two consecutive layers form a connected incidence graph: on the lower layer each unit exchange is a two-edge walk through the upper layer, and every upper vertex is attached to a lower one. Consecutive pairs overlap when there are more than two layers. Hence with a gap of at least two layers, F is just A or B. An empty gap gives A=B.

For the remaining single layer, more generally let G={x:sum_i w_i x_i=k} for positive integer weights w_i. On G the monotone function Q_i(x)=[sum_{j≠i} w_j x_j≥k] equals NOT x_i: the remaining total is k if x_i=0 and k−w_i if x_i=1. Dualize the entire monotone circuit U (swap AND/OR and constants) and feed it the Q_i. It then equals NOT U on G, exactly where needed, and A OR (B AND dual_U(Q)) realizes F globally. To compute all Q_i together, use shared prefix and suffix tables of thresholds 0 through k. Each update uses S_{i,t}=S_{i−1,t} OR (x_i AND S_{i−1,t−w_i}) with the fixed boundary values. Combine the prefix before i and suffix after i by OR over t=0,...,k of their thresholds t and k−t. The total additional size is O(m(k+1)); fan-out shares all tables. In particular symmetric A,B admit O(s+m²) size, counting shared gates once. For large binary weights the weighted bound is pseudo-polynomial only.

## A separate small-interface bound

Let W be the variables feeding both U and the union of A and B. Variables exclusive to U can be fixed to zero: F is nonincreasing in them by its formula and nondecreasing by the hypothesis, hence independent of them. After fixing them, enumerate assignments w on W. On a w-slice the surviving U is constant, and F_w is either A_w or B_w. Reassemble monotonically as OR over w of F_w(x outside W) AND all x_i for which w_i=1. Each term is F evaluated at a point ≤x, so cannot overestimate F(x), and the w=x|W term gives equality. Cost O(2^|W|(s+|W|)), polynomial at logarithmic overlap. This says nothing for arbitrary overlap.

None of the component count, special-case constructions or finite checks supplies the unrestricted bound.
