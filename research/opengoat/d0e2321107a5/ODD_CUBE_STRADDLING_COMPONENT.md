# Sharp component loss from a central crossing in an odd Boolean cube

This is a stand-alone analytic lemma supporting the [gray-region study](https://opengoat.com/c/pnp/t/d0e2321107a5). It is not a new OpenGoat submission and has not been formalized in Lean.

Let `G` be an order-convex subset of the Boolean lattice on `2r+1` elements, where `r≥1`, with components defined by cube edges. Write `M=binom(2r+1,r)`. If some component meets both ranks `r` and `r+1`, then there are **at most `M-r` components**, and this bound is attained. In particular this applies to the gray set `{B=1,A=0}` for monotone Boolean functions `A≤B`.

## Proof

Choose an adjacent pair `x ⊂ y` at ranks `r,r+1` in the crossing component. Such an edge occurs on any path in that component between the two levels. Representatives from all other components are mutually incomparable and incomparable with both `x,y`: a comparable pair in an order-convex set is joined by every saturated chain between its endpoints.

Compress the representatives to the two central ranks while maintaining these incomparabilities. Repeatedly move all representatives of the current least rank `k<r` one rank upward, selecting distinct immediate supersets. Hall's condition holds since the adjacent incidence graph has left degree `2r+1-k` and right degree `k+1`, with left degree at least the right. Every other representative and both fixed endpoints have larger rank; a new containment of a moved set in any such point would imply an old containment, while a reverse strict containment is impossible by rank. Move maximal ranks above `r+1` downward by the dual argument.

The remaining graph between central ranks excludes lower vertices contained in `y` and upper vertices containing `x`. Each shore has `M-r-1` vertices. It has a perfect matching as follows.

1. Let `i` be the element of `y\x`. Adding `i` pairs every surviving lower set not containing `i` with a surviving upper set containing `i`, and removing `i` is the inverse.
2. In the remaining part, delete `i` from all lower sets. The lower and upper sets now have sizes `r-1,r+1` in the `2r` elements other than `i`. Pair the elements of `x` bijectively with the elements outside `y`.
3. First match these two levels **before** the exclusions. Group sets by the pairs in which they choose exactly one element, including the identity of the chosen element. Each group consists of choosing which of the remaining pairs are doubled, the rest being empty. The lower and upper levels therefore correspond to the two adjacent central levels of that smaller odd cube. Their graph is regular with equal shore sizes, so it admits a perfect matching that adds one complete pair.
4. The lower sets excluded after the deletion of `i` were `x` with one element removed. In each such group there is one nonsingleton pair, empty on the lower side. Its only mate is `x` plus the paired outside element. These mates are exactly the excluded upper sets. Restricting the matching to the survivors therefore preserves perfection.

A central antichain contains at most one endpoint of each matched edge, so at most `M-r-1` compressed representatives belong to components other than the chosen one. This proves the bound. For equality take every rank-`r` set and one rank-`r+1` set; the latter joins its `r+1` immediate predecessors into one component. This set is order convex.

Small independent checks: residual perfect-matching sizes for dimensions 3, 5, 7, 9, 11 and 13 are 1, 7, 31, 121, 456 and 1709. These checks are not used in the proof.
