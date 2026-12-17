# General moment tests for local phase coverage

Consider m≥2 nonnegative integer counts totaling m+r, where r is the number of spare pieces. Write d=2 ceil((r+1)/2) and P(X)=product of (X−j) for j from 1 to d. For integer X≥0, P(X)>0 at zero and above d, and is zero on 1..d. Complete coverage bounds each bin count by r+1≤d, so it holds exactly when sum P over the bins vanishes. Raw moments through degree d suffice. This need not be the best degree: for r=2, [the cubic test](LOOSE_FIBER_MOMENTS.md) is sharper. Exact small enumeration checked 15,659 profiles for m=2..6 and r=0..5.

## Failure of any fixed degree uniformly in r

Fix a degree D≥2. Count multiplicity C(D+1,j) of each j, 0≤j≤D+1, in the even or odd profile according to j's parity. Both profiles have m=2^D entries and total (D+1)2^(D−1), hence r=(D−1)2^(D−1). The (D+1)st finite difference of X^k is zero for k≤D, which is exactly the difference of the two moment sums up to sign. But the even profile contains zero and the odd profile does not. At D=3, the profiles are (0,2,2,2,2,2,2,4) and (1,1,1,1,3,3,3,3). Identical added counts of one extend this example to larger m at fixed spare count; with one padding bin one may also grow its count simultaneously to increase r. Exact finite checks verified the examples for D=2..6.

These are local tests on assignments, not evidence that the ambiguous profiles arise in a specific projective layout. A simultaneous phase assignment across different fibers still needs separate checking. The degree bound and matching-moment construction are analytic, not claimed formal or published to OpenGoat.
