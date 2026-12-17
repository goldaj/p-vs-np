# Two extra coordinate kernels in every degree

For a fixed nonzero symmetric table of GF(2) degree d≥3, ignored blocks of size h≥2, and at most d+3 terms, the exact minimum ambient dimension is

    d*h + (h mod 2).

Together with [the small-degree cases](COORDINATE_KERNEL_TWO_EXTRA_LOW_DEGREE.md), this closes the two-extra support budget. It is not a bound for unrestricted approximate MOD3 decompositions.

Let m=d+3≥6. The [transversal criterion](COORDINATE_KERNEL_OPTIMALITY.md) asks for at least m−2 points to hit all m blocks. For each coordinate record the set S of its incident blocks. Membership in four or more would alone cover four blocks and save three choices, so |S|≤3. The union size is mh minus the total overlap mass, where a point of multiplicity j contributes j−1.

## If any point has a triple membership
Fix one actual triple T. No other membership may contain two blocks outside T, because two points would then hit at least five blocks and save three choices. Put price 1 on each block of T and zero elsewhere. Every point pays at least |S|−1, and the fixed actual point of type T pays 3 for overlap 2. Thus total overlap is at most 3h−1.

## If every coordinate is in at most two blocks
Create the graph of nonempty pair intersections. Its matching number is at most two, otherwise three points hit six blocks. Weight its edges by intersection size; weighted incident sums are at most h. Normalized by h this is a fractional matching. At an extreme point, each connected component of positive edges is a single edge of weight 1 or an odd cycle with all edge weights 1/2. For completeness, if all weights in a connected support component are below 1, any leaf is unsaturated. Extremality requires at least as many saturated vertices as positive edges, else a nonzero signed edge perturbation preserving the tight constraints works in both directions. A tree has at least two leaves and violates that count. A non-tree then has as many edges as vertices, all vertices saturated and no leaves: a cycle. Alternating changes rule out even cycles, and the odd cycle equations give 1/2.

Because the integral matching number is at most two, the fractional optimum is at most 3, with equality only on a support consisting of two disjoint triangles. If those triangles exist, each must be an isolated component of the whole graph. A cross edge leaves one matching edge in each triangle; an edge from a triangle to any other vertex leaves one in that triangle and one in the other triangle. Either would give three matching edges. Consequently when the fractional optimum is 3, total intersection weight is at most 2 floor(3h/2); when it is below 3 it is at most 5/2, which also gives the stated bound after rescaling.

Combining cases, overlap is at most 3h for even h and 3h−1 for odd h. Two isolated weighted triangles attain that bound: for h=2r, use pair-intersection sizes (r,r,r) in each triangle; for h=2r+1 use (r+1,r,r) and one private coordinate on the short block. Make the other m−6 blocks mutually disjoint and disjoint from the triangles. A hitting set needs at least two points per triangle and one per disjoint block, giving exactly m−2. If fewer than m terms are used, the [one-extra threshold](COORDINATE_KERNEL_ONE_EXTRA.md) is not smaller than dh+(h mod 2).

The proof is analytic; a finite incidence-graph regression on 9,041 qualifying graphs through six vertices corroborated the fractional extremum (ten labeled cases of two triangles attain 3). No Lean certificate or OpenGoat submission.
