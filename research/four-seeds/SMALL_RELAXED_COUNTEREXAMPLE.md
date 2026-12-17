# Minimal relaxed four-seed counterexample

**Status:** exact written witness for the relaxation of [og-6397ca1427e5](https://opengoat.com/c/pnp/t/6397ca1427e5.json), not a legal counterexample to the ordered graph problem. This does not claim to reconstruct the quorum's proof artifact.

At m=2 use only triples A1 B1 C1, A2 B2 C1, A1 B2 C2. All six vertices occur; fixing the four seed weights A1,A2,B1,B2 determines C1 and C2. At m=1, incidence forces the single available triple, whose cover weights form the standard simplex; it cannot give a fractional vertex, so m=2 is least for the relaxation.

Write the six weights as a1,a2,b1,b2,c1,c2. The first two constraints give t=a1-a2=b2-b1. Either equal-seed slice forces t=0, hence both equal-seed slices are the simplex a+b+c=1 with all three coordinates nonnegative, copied to both entries per colour. Their vertices are the binary shore indicators. The full cover has fractional vertex (1/2,0; 0,1/2; 1/2,0): the three cube equalities a2=b1=c2=0 leave this as the only solution of the triangle equations. As coordinate lower bounds support the polytope, their intersection is a face; a singleton face is a vertex.

For t≥0 write a2=x,b1=y. Then c1=1-x-y-t and c2=1-x-y-2t, and the feasible half is x,y,t≥0, x+y+2t≤1. For t≤0 write d=-t,a1=x,b2=y. The other half has c1=1-x-y-d,c2=1-x-y and x,y,d≥0, x+y+d≤1. Thus the unit-positive difference is infeasible; the unit-negative difference forces the binary assignment (0,1;1,0;0,1). Axial unit differences (one pair equal, the other unequal by one) cannot occur at all, as the differences are tied. This is the loss of independent seed propagation. At t=0 the three binary shore indicators also remain legitimate full-polytope vertices.

## Triangle count and both ordering rules

The three supplied triples already exceed 3m-4=2. A prefix ordering that puts all four uncharged seeds first also forces both first triples to charge C1, violating the one-triangle-at-the-last-vertex condition. The three listed triples do not share an edge, so on the list the shared-edge rule is vacuous (but a list need not be an actual tripartite graph's triangle set).

Pairwise edge closure adds precisely A1 B2 C1; its sum on the witness is 3/2, so the fractional vertex is excluded even before imposing an ordering. In the closed graph, this added central triangle shares its three respective edges with the original three triangles. The shared-edge rule would require each central vertex to be later than the other two, which is impossible in a total order. The prefix rule **alone**, if the uncharged seed constraint is dropped, does not exclude closure: put all three central vertices first, then the three degree-one-in-triangles tips. This ordering charges each outer triangle to its own distinct tip. With the four designated seeds uncharged, the count cannot fit the two C slots at all.

Therefore the relaxed implication fails sharply, the lost propagation is explicit, and the witness does not challenge the legal ordered conclusion. No general minimality assertion beyond m=2 for the relaxed implication is made.
