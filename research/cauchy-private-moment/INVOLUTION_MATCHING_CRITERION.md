# When a fixed rational Cauchy matrix attains the 2d−1 edit floor

**Status:** independent written supplement and exact finite check. Not formalized in Lean, not submitted to OpenGoat, and no priority claim. Contributions to the proof include a separate research pass and an independent reproduction.

Take C_ij=1/(x_i−y_j) over Q with distinct row poles, distinct column poles and disjoint pole sets. Fix d≥2 with 2d−1≤n and set k=d−1. The minimum number of entry changes to attain nullity at least d is exactly 2d−1 **if and only if** there are 2d−1 disjoint row/column pairs joined by one nonidentity Möbius involution. The pairs form a matching. In (sum, product) coordinates the criterion is collinearity of their points on a nondegenerate involution line cxy−a(x+y)−b=0, where −a²−bc≠0; the map is y=(a x+b)/(c x−a). Hence it can be checked by intersecting the pole pairs with candidate lines through two matching edges, without searching values of edited entries.

## Reduction to changing diagonals

The [total-nonsingularity floor](SYMMETRIC_CAUCHY_CORANK.md) says a 2d−1-edit witness at corank d must be a matching. For matching row and column selection matrices U,V and nonzero edit diagonal D, the kernel of C+U D V^T is isomorphic to that of D^-1+V^T C^-1 U (multiply by C^-1 and eliminate one vector). The compression is of size 2k+1 and must have rank at most k. A disjoint unchanged k-square minor makes that rank exactly k. Standard Cauchy inverse scaling ([inverse formula](https://www.math.utah.edu/~alberts/notes/cauchy-determinant-formula/c_det_formula/#formulas-for-the-inverse)) turns the compressed inverse block into a diagonally scaled Cauchy block on the matched poles, with shores swapped. Scaling the independent row/column factors changes neither ranks nor locations of the allowed diagonal corrections. An involution pairs the poles in either direction.

## Necessity: swap between disjoint pivot sides

For each matching index i, partition the other 2k indices into R,S of size k. The off-diagonal R-by-S pivot is invertible. Rank k forces the completed diagonal to be C[i,S] C[R,S]^-1 C[R,i], so its correction from the original diagonal is, by the Cauchy determinant ratio for appending the same row and column index,

    - C_ii * prod_{j in R} (x_i-x_j)/(y_i-x_j)
           * prod_{j in S} (y_i-y_j)/(x_i-y_j).

All factors are nonzero. Any j and l distinct from i can go to opposite sides of such a partition. Swapping them preserves the same forced correction, hence the ratio of the row and column factors is the same for every j≠i. With h(t)=(x_i−t)/(y_i−t), this ratio is h(x_j)h(y_j)=lambda, independent of j and nonzero. Thus F=h^-1 composed with z↦lambda/z composed with h pairs all selected poles, including x_i to y_i (zero to pole). It is a nonidentity involution over Q.

## Sufficiency, including nonsplit real involutions

A nonidentity Möbius involution in characteristic zero has two distinct fixed points over an algebraic extension. Conjugate it to z↦−z by sending those points to 0 and infinity. No paired pole is fixed (the two original shores are disjoint), so the transformed row poles are nonzero finite t_i, the transformed column poles are −t_i, and there are no opposite row-pole pairs. The Möbius difference identity rescales each row and column separately, reducing the block over the extension to 1/(t_i+t_j).

For completeness, put p(z)=prod_i(z−t_i)=P(z²)+z Q(z²). At each t_i, p(−t_i)≠0 and Q(t_i²)≠0, so f=−P/Q takes value t_i at t_i². The off-diagonal symmetric block is the divided difference of f at these 2k+1 nodes. Complete the diagonal by f' at each node. A common-denominator form of the divided difference has numerator (−P(X)Q(Y)+Q(X)P(Y))/(X−Y), of degree less than k in each variable after cancellation, since P and Q have degree at most k. Its evaluation factors through k monomials, hence the completed matrix has rank at most k. Undo the diagonal scalings. Even though the conjugation may not be real or rational, every completed diagonal entry is forced by the disjoint invertible pivot above, so it is rational. The corrections are all nonzero by the nonsingularity of the unedited pivot-plus-one Cauchy minors, so the matching edits obtained by taking reciprocal compressed diagonal entries exist over Q.

## Exact check and limitations

[Exact rational audit](involution_matching_audit.js) compared the pole criterion with the rank of the forced completion on all 120 matchings in each of four five-pole examples. One matching works for row poles 1,…,5 and column poles −1,…,−5; one works for the column poles −1,−1/2,…,−1/5 (involution z↦−1/z with no real fixed points); none works for {7,11,17,29,53} or for the near miss {−1,−2,−3,−4,−6}. All 480 matched the test. On generic rational pole data the finite collinearity conditions fail, giving at least 2d edits. This does not claim that 2d is attainable generically or yield an intermediate-rank asymptotic improvement.
