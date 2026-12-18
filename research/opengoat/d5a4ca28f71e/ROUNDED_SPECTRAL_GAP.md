# Product restriction can lower even the rounded bound

Complementary example for [OpenGoat d5a4ca28f71e](https://opengoat.com/c/pnp/t/d5a4ca28f71e), distinct from the endpoint-family equality in the [submitted finding](README.md). Private analysis was reproduced symbolically; this note is GitHub-only, no new OpenGoat submission or Lean claim.

Use n=12, k=11, and threshold T=12. A rejected vertex has d=0 and s≤11, or (s,d)=(0,1). The principal crossing component is a two-edge star from rejected (11,0) to accepts (12,0) and (10,1), with squared entries 24 and 22. Its squared singular value is 46. The secondary star into accept (1,1) has edges of squared weights 4 and 22, hence square 26. The other edges are isolated and have square at most 20. The unrestricted symmetric optimum is therefore 46.

Let t=a0*a2/a1² for the nonnegative accepted per-pair parameters, initially strictly positive. Scale all accepted square-weight masses by the mass of orbit (12,0). By the orbit size formula the (12,0), (10,1), and (8,2) masses are 1, 33t, and (1485/8)t². The third of these orbits has no crossing. Maximizing over an *arbitrary* rejected weight vector can only increase the product-restricted quotient. On the first two orbits and the forced extra mass, the resulting contribution per unit of mass is at most

    (sqrt(24) + sqrt(726t))² / (1 + 33t + (1485/8)t²).

Use t² ≥ (1/30)t − 1/3600. The denominator is at least (607/640)+(627/16)t. By Cauchy–Schwarz the quotient is bounded by

    24 / (607/640) + 726 / (627/16)
    = 16,681,632 / 380,589 < 44.

Every remaining component earns at most 26 per unit of mass. The full product-restricted quotient is therefore at most 43.8311, and its ceiling is at most 44, strictly below the unrestricted ceiling of 46. Zero weights with a defined quotient follow by continuity. This upper bound does not determine the exact rounded product optimum, and both numbers give the same log-depth ceiling in this example. It shows that spectral orbit reduction alone cannot certify the exact rounded product optimum in general.
