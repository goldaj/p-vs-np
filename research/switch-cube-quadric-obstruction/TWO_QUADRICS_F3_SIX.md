# Exactly three two-quadric pieces cover the six-dimensional F3 torus

A piece means a common zero set of at most two quadratic equations, contained in the torus; arbitrary overlap is allowed. Write its reduced indicator on the sign cube as χL, where χ is the product of six signs. Its degree before factoring χ is at most 8, so L has degree at most 2. In L²=χL, the left Fourier support has degree at most 4, while the right has degree at least 4. Thus L must be homogeneous quadratic. The constant coefficient in L² is the number of nonzero coefficients of L, taken in F3, so that count is divisible by 3. This justifies the sole early arithmetic filter in the exhaustive enumeration of 3^15 coefficient tables.

The checker finds 192 indicators of support size 24, 160 of size 36, and 60 of size 48, all distinct. It also checks equality of support-mask families independently: the 48-support indicators are exactly matching patterns and the 36-support indicators exactly products of two three-coordinate pieces.

## Why size 48 is unrealizable

For a matching pattern the six variables are paired and the set of 48 consists of the six allowed assignments of three pair-products A,B,C (out of eight), each with eight lifts. The two missing product assignments are antipodal. Suppose a quadratic were zero on all these points. Decompose its torus restriction under independently flipping both signs of each variable pair. In F3 the group order 8 is invertible, so each character component (the projector is a signed sum of the eight shifts) also vanishes on the 48 points.

- The invariant component is affine in A,B,C. A nonzero nonconstant affine form on three signs fixes at most one value of an active coordinate for each setting of the other two, so vanishes at at most four settings. A nonzero constant vanishes nowhere.
- A one-pair character component is a representative sign times an affine form in its pair product; both product values occur.
- A two-pair character component is a product of representative signs times a bilinear form of their pair products. The six allowed settings project to all four assignments of these two products, since the two removed settings are antipodal. A multilinear form vanishing on this entire sign rectangle is zero.
- No three-pair component can occur in a quadratic.

Hence every quadratic that vanishes on the 48 points vanishes on the whole torus. An intersection of such equations cannot have precisely that 48-point support.

## Lower and upper bounds

The 160 size-36 masks come from 10 unordered partitions into triples and four possible omitted antipodal classes in each triple. Every pair of distinct masks intersects in at least 16 points, so the union of two covers at most 56. A union using a piece of size at most 24 covers at most 60, and equal pieces only cover 36. Three pieces suffice by choosing a single 3+3 partition and three different antipodal exclusion labels, using the same label in both blocks for each piece: a point forbids at most two of the three choices.

Run `g++ -O3 -std=c++17 check_r2.cpp -o check && ./check`. The output gives the support distribution, exact family-equality checks, and minimum overlap. This is a finite integer computation plus the displayed reduction; not a Lean theorem and not an OpenGoat submission. At 20:01 UTC the parent task was explicitly waiting for owner disposition, so no attempt was made to post over that restriction.
