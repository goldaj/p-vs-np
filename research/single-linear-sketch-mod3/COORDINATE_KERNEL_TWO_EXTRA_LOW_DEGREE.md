# Two extra coordinate kernels at binary degrees one and two

For a fixed nonzero symmetric table of GF(2) degree d, each term ignores a block of h≥2 coordinates. With at most d+3 terms, the exact minimum ambient dimension is ceil(4h/3) for d=1 and ceil(9h/4) for d=2. These statements are for fixed tables, not global approximation of MOD3.

## Four blocks for degree one

The [transversal criterion](COORDINATE_KERNEL_OPTIMALITY.md) requires hitting-set number at least two. For four blocks no coordinate may belong to all four, so 4h incidences need at least ceil(4h/3) points. Three or fewer blocks cannot improve it by the [one-extra result](COORDINATE_KERNEL_ONE_EXTRA.md).

For h=3r use r points of each of the four possible triple-membership types. For h=3r+1 add a point in each of two disjoint pairs covering all four blocks. For h=3r+2 add two triple-membership points with different excluded vertices, and one point in precisely those two excluded blocks. All blocks have size h, and no point hits every block. The h=2 case can use three distinct 2-sets on three points, with empty global intersection.

## Five blocks for degree two

Now no two points may cover all five blocks. No point can have membership at least four; when a triple type occurs, its complementary pair cannot occur within any membership type. In particular any two distinct occurring triples intersect in at least two blocks. Write the union cardinality as 5h minus the overlap mass, where each element of multiplicity j contributes j−1 to overlap mass.

Choose nonnegative prices on blocks such that for every occurring membership type S the sum of its block prices is at least |S|−1. Total overlap mass is at most h times the total price. The following cases give total price at most 11/4.

* No triple type: assign 1/2 everywhere. One triple type: 2/3 inside, 1/3 outside, since its complementary pair is absent.
* Exactly two triple types: on their shared two blocks use 3/4, on the two distinct extras use 1/2, and on the remaining block use 1/4. The only inappropriate pairs would be the remaining block with one of the extras; these are the two forbidden complements.
* Three or more triple types: they share a common pair or all lie on four blocks. To see the dichotomy, start with abc and abd. If a third triple does not contain ab, it must be acd or bcd; abe can no longer occur, and all allowed triples are on the four named blocks. In the common-pair case, complementary-pair exclusions forbid all pairs between the other three blocks; use price 1 on each core block, zero elsewhere. For exactly three triples on four blocks, they share one core block, and the fifth can meet only that core. Use 1 at the core and 1/2 at the other three. For all four triples on four blocks the fifth is isolated; use 2/3 at the four.

The lower bound is therefore 5h−floor(11h/4)=ceil(9h/4). Fewer blocks do not improve it by the one-extra theorem. To attain it, write h=4r+s. On blocks 0 to 4, use x=r+[s≥2] points of type 012 and y=r+[s=3] of type 013. Let u=min(h−x−y,h), v=min(h−x−y,h−u). Use u, v and h−max(x,y) points of types 04, 14 and 23 respectively, and fill remaining deficits with private points. The active triples have no complementary pair in the support. Thus no pair of points hits all five, and the overlap mass is floor(11h/4) by the four residues of h.

The same pair-only calculation cannot upper-bound this general model, because triple membership can strictly increase overlap. Small enumeration found the first four-block dimensions for h=2 through 6, and the five-block construction was verified for each h=2 through 32 by the direct two-point condition (see script). Analytic and finite checks only; no Lean certificate or OpenGoat submission.
