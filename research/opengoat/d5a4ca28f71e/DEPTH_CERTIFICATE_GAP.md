# Product restriction changes the KW depth certificate

A stronger complement to the [first rounded spectral gap](ROUNDED_SPECTRAL_GAP.md), for the same paired-threshold question. GitHub only: this note has not been submitted to OpenGoat or formalized in Lean.

Use n=k=T=17. Reject precisely the types (s,0) for 0≤s≤16, because the total score is s in the absence of doubles. The top component is a two-edge star from the (16,0) reject orbit to the (17,0) and (15,1) accept orbits, with squared entries 34 and 32. Indeed a zero-to-single or a single-to-double bit edit, respectively, reaches them. The other components are isolated edges with square 2s≤30. Thus the unconstrained orbit quotient is exactly 66 and its KW depth certificate is 7.

For positive product weights the accepting orbits (17,0), (15,1), and (13,2) have the same total number of ones. With t=a0*a2/a1² and after scaling by the all-singleton orbit mass, their squared masses are 1, 68t, and (1785/2)t². The last orbit has no rejecting neighbor. Even granting an unrestricted rejected vector, the top star can contribute per unit of these three masses at most

    (sqrt(34) + sqrt(2176t))² / (1 + 68t + (1785/2)t²).

Since t²≥t/60−1/14400, the denominator is at least (1801/1920)+(663/8)t. By Cauchy–Schwarz the bound is at most 34/(1801/1920)+2176/(663/8)=74,632,448/1,194,063<63. The other components earn at most 30 per unit of remaining mass. Zero-weight cases with a defined quotient follow by continuity.

Conversely, let the singleton weight tend to infinity on both sides, with the two other weights fixed at one. The accepted vector tends to its (17,0) orbit and the rejected vector to (16,0), giving quotient tending to 34. Hence the best rounded product-weighted certificate is **exactly 6 in depth**; it cannot reach the unrestricted certificate of 7. We have not computed the exact product optimum in leaves, nor the actual protocol depth. This comparison is solely between what the two weighting methods certify.
