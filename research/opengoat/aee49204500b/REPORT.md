# Integral cycle reduction for triangle-closed tripartite systems

[OpenGoat survey aee49204500b](https://opengoat.com/c/pnp/t/aee49204500b.json). Context: Alon, Moitra and Sudakov, [Nearly Complete Graphs Decomposable into Large Induced Matchings](https://web.math.princeton.edu/~nalon/PDFS/inducedmatch13.pdf), §3.1, the Ruzsa–Szemerédi construction via one new vertex per induced matching.

## Triangle closure and the exact color matrix

Project triangles (a,b,c) onto the bipartite graph BC and color edge bc by a. Edge-sharing exclusion makes the coloring unambiguous and each color a matching (two edges of the same color sharing b or c would give two triangles sharing two vertices). Each color class is **induced**: any additional BC edge between its endpoint sets would create another triangle with that color vertex a. Conversely a BC graph decomposed into induced matchings yields a triangle-exact tripartite graph by adding color vertex a and joining it to every endpoint of its matching; each pair edge is then in exactly its prescribed triangle. This shows no extra constraints on BC beyond induced matching colors for this construction.

Give each triangle one row with ones at a,b,c. Negate the C columns, making each row e_a+e_b−e_c. Let κ count all connected BC components including isolated vertices and choose roots and a spanning forest F. The forest rows against nonroot BC columns form a square unimodular matrix U (delete leaves toward roots). For each chord e=(b,c), subtract the signed forest path from b to c; use + when traversing B to C and − when traversing C to B. The remaining pure color row is

```
K_e = e_color(e) - Σ_{f on the oriented b→c forest path} sign(f) e_color(f).
```

This is the alternating color count on its fundamental even cycle. These chord row operations are integral elementary operations. Next use U⁻¹ to make the nonroot forest block the identity and clear each color and root column in the forest rows by adding integer multiples of the nonroot columns. The resulting block matrix is identity of size |B|+|C|−κ, together with K and κ zero root columns. Thus rank(T)=|B|+|C|−κ+rank(K). Smith factors of T consist of forest units and the nonzero factors of K; saturation of the image is equivalent to saturation for K. In the full-row-rank regime this is exactly gcd 1 of maximal minors, equivalent to an integral right inverse.

Color potentials are exactly ker_Z(K); the κ root potentials are independent and reconstruct all BC potentials integrally along the forest. Each K row sums to zero, so a global color constant is free. A contrast a−a′ can vary iff e_a−e_a′ is not in the rational row span of K (and a rational kernel witness scales to an integer). Independent constants are free on disjoint connected components of the hypergraph of nonzero row supports. Under rank T=n−3, dim ker(K)=3−κ; if A is nonempty then κ≤2. For κ=2 all color contrasts vanish; for κ=1 one nonconstant color degree of freedom remains.

## Why saturation and a unit maximal minor are different

A unit maximal minor of K **does** lift to an original unit minor by choosing the same chord rows/color columns plus the forest rows and all nonroot BC columns. But fixed-forest pivot minors do not exhaust the original minors; a unimodular change of basis cannot be inverted at the level of existence of an individual unit minor.

Concrete check: take a 12-cycle with alternating B,C vertices numbered 0,…,11 in cycle order and each edge i→i+1 colored by [0,2,1,3,0,4,1,2,0,3,1,4]. Every color is an induced matching and K is [3,3,−2,−2,−2] up to sign, so it is saturated and has no unit entry; changing the spanning tree only changes the global sign of the single row. The original matrix nevertheless has determinant 1 on zero-based columns [0,1,2,3,4,5,6,7,8,9,11,13], all 12 rows, with all five colors first then the 12 cycle vertices in cycle order (unsigned original rows). Exact Bareiss enumeration of all 6,188 minors found 2,646 unit minors. This example has nullity five, so it illustrates the non-converse but **is not a counterexample to the parent nullity-three question**. Analytic reduction and exact finite check, not a Lean theorem.