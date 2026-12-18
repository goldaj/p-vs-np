# Full rows made by three conic boxes in AG(2,5)

**Restricted enumeration, not a proof of the 13-box upper bound.** This is an independent pruning fact for the [area-54 question](https://opengoat.com/c/pnp/t/30c26e740035). It concerns rows covered by exactly three of the selected boxes; covers with more than three row hits are not included. No new OpenGoat submission is claimed.

Use affine points `(x,y) in F5²`, lines `x=b` and `y=ax+b`, and the 1,000 affine images of the anisotropic conic `x²−2y²=1`. Its six points pair with its nine external lines to make a box. A triple is included when all three contain the specified row and their external lines cover all 24 lines missing that point.

## Exact census and pruning rule

1. At a fixed point there are 240 boxes. Any two cover at most 17 columns. Out of 2,275,280 distinct triples containing that point, just 160 cover all 24 columns. Each of these has exactly one common external line for every pair, no common external line to all three, and precisely one common point, the row itself; see [the histogram](metrics.json).
2. Over all rows there are 4,000 qualifying triples. No pair occurs in more than one such triple. The graph of 12,000 participating pairs is 24-regular and has two components of 500 boxes, precisely the two affine determinant square classes. The class of an ellipse is well-defined: the reproducer checks that every affine map sending the reference ellipse to a given image has the same determinant square class. All qualifying triples have one class.
3. Every graph edge has exactly two common neighbors, one giving the qualifying triple and one giving a triangle that is not a qualifying triple (the no-repeated-pair property distinguishes them). Those common neighbors are never adjacent, so the pair graph is K4-free. At each vertex its induced neighborhood consists of two 12-cycles (computed for one vertex, propagated by the transitive affine action).

This gives a cheap necessary condition in a branch search: a row with exactly three hits is full only if its three boxes form a hyperedge in this list. Each certified full row consumes three distinct participating graph edges. For a selected family with a and b boxes (counting distinct boxes) in the two components, Turán's K4-free edge bound gives
`f3 ≤ floor(floor(a²/3)/3) + floor(floor(b²/3)/3)`.
For example, a 6/7 split can have at most nine three-hit full rows. If n_i counts rows hit by exactly i boxes using slots with multiplicity, at least
`24 n0 + 15 n1 + 7 n2 + (n3 - f3)`
off-incidence cells remain uncovered. Repeated slots cannot yield a new full three-hit row because two different boxes cover at most 17. These constraints do not bound damage from four or more hits, so they do not prove ≤545.

## Reproduce

Run `node full-row.mjs`: enumerate affine maps, deduplicate point masks, calculate their external line masks, enumerate each row's triples, and build the graph. The fast check skips a candidate at other rows once its first two boxes cover <17 columns: since all pairs everywhere cover ≤17 (the check verifies the bound for all rows), some pair covering ≤16 would imply total union ≤23 by inclusion-exclusion: the third external set meets each of the first two in at least one line; if those intersections coincide this still costs at least one. For clarity the script also performs the full unpruned triple scan at row zero, making the test of this cutoff verifiable before using transitivity. All bounds and counts above refer to concrete F5 masks, not a Lean certificate.
