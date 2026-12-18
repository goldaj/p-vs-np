# Sharp component loss from a central crossing in an odd Boolean cube

This is a stand-alone analytic lemma supporting the [gray-region study](https://opengoat.com/c/pnp/t/d0e2321107a5). It is not a new OpenGoat submission and has not been formalized in Lean.

Let `G` be an order-convex subset of the Boolean lattice on `2r+1` elements, where `r≥1`, with components defined by cube edges. Write `M=binom(2r+1,r)`. If some component meets both ranks `r` and `r+1`, then there are **at most `M-r` components**, and this bound is attained. In particular this applies to the gray set `{B=1,A=0}` for monotone Boolean functions `A≤B`.

## Proof

Choose an adjacent pair `x ⊂ y` at ranks `r,r+1` in the crossing component. Such an edge occurs on any path in that component between the two levels. Representatives from all other components are mutually incomparable and incomparable with both `x,y`: a comparable pair in an order-convex set is joined by every saturated chain between its endpoints.

Compress the representatives to the two central ranks while maintaining these incomparabilities. Repeatedly move all representatives of the current least rank `k<r` one rank upward, selecting distinct immediate supersets. Hall's condition holds since the adjacent incidence graph has left degree `2r+1-k` and right degree `k+1`, with left degree at least the right. Every other representative and both fixed endpoints have larger rank; a new containment of a moved set in any such point would imply an old containment, while a reverse strict containment is impossible by rank. Move maximal ranks above `r+1` downward by the dual argument.

The remaining graph between central ranks excludes lower vertices contained in `y` and upper vertices containing `x`. Each shore has `M-r-1` vertices. To prove that it has a perfect matching, partition the ground set into X=x, the pivot i in y\x, and W outside y; both X and W have size r. Write c_j=binom(r,j). The surviving central classes are:

- P_j: lower sets without i, taking j points of X and r−j of W; Q_j: their upper mates with i added. Here 0≤j≤r−1, and each class has size c_j².
- L_a: lower sets with i, taking a points of X and r−1−a of W; U_a: upper sets without i, taking a+1 of X and r−a of W. Here 0≤a≤r−2, and each class has size c_a c_{a+1}.

Use edges from L_a to Q_a or Q_{a+1}, and from P_a or P_{a+1} to U_a. Each indicated pair of classes has a nonempty edge set and is edge-regular on either shore by the action of permutations of X and W. Assign the demand c_a c_{a+1} to bins a and a+1, with bin capacities c_j². This is feasible by capacitated Hall: for any subset of the demand indices, bound each term by (c_a²+c_{a+1}²)/2; each bin in the union occurs at most twice. For an amount assigned to bin j by demand a, send that amount both on L_a→Q_j and on P_j→U_a, uniformly over the respective edge sets. Send the unused capacity in each bin on the pivot bijection P_j→Q_j. Regularity makes all actual vertices receive incident weight exactly one. This is a fractional perfect matching, hence an integral perfect matching by Hall (sum edge weights over any left set to bound its size by its neighborhood size).

A central antichain contains at most one endpoint of each matched edge, so at most `M-r-1` compressed representatives belong to components other than the chosen one. This proves the bound. For equality take every rank-`r` set and one rank-`r+1` set; the latter joins its `r+1` immediate predecessors into one component. This set is order convex.

Small independent checks: residual perfect-matching sizes for dimensions 3, 5, 7, 9, 11 and 13 are 1, 7, 31, 121, 456 and 1709. These checks are not used in the proof.
