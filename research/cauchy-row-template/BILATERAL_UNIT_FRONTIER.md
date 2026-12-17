# Bilateral unit budgets: exact frontier and asymmetric saturation

Independent supplement to the adopted unilateral finding, not an OpenGoat submission or Lean certificate. In the same private-prime model, each template color must be a forest and every forest on its cells is realizable by choosing row and column potentials per tree. A degree budget here counts distinct template colors at a vertex, not edges.

## Balanced unit rows and columns; all positive color budgets

Let there be k unit-budget rows and k unit-budget columns, M,N>=1 free rows and columns, and r>=1 colors. With no additional restriction on the free vertices, the exact maximum number of agreements is

    min(MN + k(M+N+1), 2k + r(M+N−1)).

For a color with a assigned unit rows and b assigned unit columns, all its forest edges number at most a+b+M+N−1. Summing gives the second bound. For edges touching a unit, if a or b is zero there are at most Na+Mb. Otherwise the forest bound gives at most a+b+M+N−1 <= Na+Mb+min(a,b): the difference is (N−1)(a−1)+(M−1)(b−1)+(min(a,b)−1). Count each unit once across colors, and add at most MN free edges, obtaining the first bound.

For r<=k assign each color a nonempty disjoint group on each unit shore. Its graph of assigned units and all free vertices with only unit-incident edges is connected; take a spanning tree. The trees of different colors do not compete for any edge. This attains 2k+r(M+N−1). For r>=k, use k paired double stars (one matched unit pair, each joined to all free opposite vertices) plus f=r−k fresh forests on the free rectangle. The maximum union of f forests in K_(M,N) has min(MN,f(M+N−1)) edges. To see it via the [Edmonds–Fulkerson matroid partition framework](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p147_A1b.pdf), minimize |E\S|+f r_G(S) over edge subsets S. In every component with a rows and b columns, its edge density ab/(a+b−1) is at most MN/(M+N−1). Thus |S| <= [MN/(M+N−1)]r_G(S). The minimum is attained by empty or full S. This attains the claimed bound for all r. At 4×4 with two unit vertices per shore, r=3 gives 13 and r=4 gives 14.

## Unequal unit counts; exact colors needed to saturate

With k>=l unit rows/columns, u=k−l, and M,N>=2 free rows/columns, the cardinality ceiling is MN+Nk+Ml+l. Achieving it requires exactly l paired double stars and u separate unmatched unit-row stars in k occupied colors. Indeed equality in the proof requires every unit counted once, Σ min(a,b)=l, and no loss in any paired color; M,N>=2 forces a=b=1 for paired colors. An unmatched row-only color cannot contain two units and remain acyclic while taking all N edges from both. The paired colors cannot take any free edge; each unmatched color may take at most one free edge from each free row, and every such extension is still a forest.

The exact total color threshold is

    k + ceil(M max(N−u,0)/(M+N−1)).

Necessity follows on the whole free rectangle by capacity. For sufficiency, split the free edges among one row partition matroid with cap u and f fresh graphic matroids. On any S, the residual beyond the partition rank is Σ_i max(deg_S(i)−u,0). On a component with a rows and b columns this is at most a max(b−u,0) <= f(a+b−1): when b>u the ratio a(b−u)/(a+b−1) is nondecreasing in a and b. Sum over components to get the matroid partition inequality, then distribute the partition class row by row to the u colors. Transpose for l>k.

The [independent finite audit](bilateral_rank_audit.js) checks the rank equalities/inequalities across complete free rectangles through four vertices per shore. It does not replace the proof above or certify unrelated template tables.
