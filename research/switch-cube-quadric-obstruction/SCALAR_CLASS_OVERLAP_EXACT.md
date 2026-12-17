# Exact minimum overlap and logarithmic size for whole scalar-class covers

We consider complete scalar families of the classified torus-confined quadrics. On projective ratios a family is the set where Q_D is a nonsquare, for Q=x²+2x(y+z)+(y−z)² and a coordinate dilation D. Throughout q is an odd prime power. These are not bounds on covers by unrestricted mixtures of individual quadrics.

## Exact minimum pair overlap

For q≥5 the minimum overlap over distinct whole families is **floor(q(q−1)/4)**; for q=3 it is 2. Use the pencil count in [the previous report](SCALAR_CLASS_COVERS.md) for the surface Q(X)=aU², Q_D(X)=aV², a a fixed nonsquare. Subtract the U=0 and V=0 sections, add their intersection back, and divide by four.

**Three distinct dilation parameters.** The two pencil endpoints have rank four and negative sign: their nonsingular determinant is det(A)(−a)=4a, a nonsquare. At each of the three middle pencil values λ=−1/(ed), where e,d denotes the corresponding pair of dilation parameters, the leading 2×2 principal minor is diagonal and its determinant is −(e−d)²/(ed). The extra U,V entries multiply it by λa², yielding a nonzero square. These three rank-four signs are all positive, so the surface count is (q+1)². The leading ternary pencil has three distinct roots. By [Reid, Proposition 2.1](https://mreid.warwick.ac.uk/3folds/qu.pdf#page=36), its two nonsingular ternary conics meet transversely in four geometric points. Each of the two discarded sections is therefore a smooth genus-one double cover of a conic (branching at those four simple points), with ≤q+1+2√q points by [Hasse–Weil](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch10.pdf#page=31). Ignoring the nonnegative add-back, overlap is ≥(q²−1−4√q)/4≥q(q−1)/4 for q≥19. Smaller fields are handled by the exhaustive small checker.

**Repeated parameters.** Signed permutation and scalar normalization reduce a nonidentity repeated dilation to (e,1,1), e≠1. The two middle pencil values −1 and −1/e have rank four and positive sign, as is seen from their leading binary forms (1−e)x[(1+e)x+2(y+z)] and (1−e)x²+(1−1/e)(y−z)², together with the U,V diagonal entries. The two negative endpoints then yield q²+q+1 surface points.

Parameterize Q=0 by [−(s−t)²:s²:t²]. The restriction of Q_D is
(1−e)(s−t)²[(1−e)(s²+t²)+2(1+e)st].
The bracket has discriminant 16e and value 4 at s=t=1. The character sum of a nonsingular homogeneous binary quadratic over P¹ is zero: in a chart where the coefficient of z² is nonzero its affine quadratic sum is the negative of that leading coefficient's character, and the infinity term cancels it. Removing the s=t term gives a boundary size q+1+χ(1−e). The opposite boundary similarly gives q+1+χ(1−1/e). They meet in 2+χ(e) points (one from s=t and 1+χ(e) from the bracket). Therefore, putting E=χ(e), A=χ(1−e), H=χ(−1),
4 overlap = q²−q+1+E−A(1+HE).
For q≡1 mod 4 a nonsquare e attains the lower value q²−q. For q≡3 mod 4 the lower value is q²−q−2, attained for E=−1, A=1. There are (q−3)/4 such e, by expanding the two indicator factors and using sum_e χ(e(1−e))=−χ(−1); at least one exists for q≥7. This proves sharpness. Small-field checking is complete for q=3,5,7,9,11,13,17 in check-scalar-class.js. The companion fast checker supplies additional finite cross-checks, not the general proof.

## A logarithmic lower bound for the number of whole families

Suppose there are r distinct coordinate ratios and q−1>4 binom(r,2). Choose a nonzero y where the r polynomials Q(1,u_i y,v_i z) have no shared roots. Each pair excludes at most four y by the resultant argument in the previous report. Every nonempty subset of k factors has squarefree degree 2k in z with square leading term. Its character sum has absolute value ≤(2k−2)√q+1 by applying Hasse–Weil to the genus-(k−1) hyperelliptic curve and removing its two infinity points.

Summing the expansion of the product of (1+χ)/2 shows at least q/2^r−r√q−r−2 choices of z are nonzero and square-valued for all r families. Here at most 2r zeros of all factors together contribute falsely, by no more than 1/2 each; one further term may be z=0. When the bound is positive one torus point is missed. Thus at least (1/2−o(1))log₂ q whole classes are needed as q grows. The previous deterministic upper gives at most (2+o(1))log₂ q such classes. The count is Θ(log q) whole classes, with Θ(q log q) individual pieces when paying for every member in the selected classes, not an unrestricted cover lower bound.

## Fast exact pair checker

The P¹ parametrization above and its D inverse parametrize the two boundary conics. Evaluate their character sums in O(q) field operations per pair and the pencil on only its at-most-five singular directions. For prime q, check-fast-overlap.js implements this in the integer residue model (with an inverse table made once per field); it cross-checks direct enumeration through q=13 and sweeps four additional primes through 151. No Lean check and no OpenGoat submission.
