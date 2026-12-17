# General coordinate-kernel threshold when extra terms are sparse

Let h≥2. For a fixed nonzero symmetric Boolean table of GF(2) degree d, allow at most d+1+t terms, each ignoring h coordinates. If d+1≥2t, the exact minimum ambient dimension is

    (d+1)h − t floor(h/2).

The proof gives a universal lower bound even outside that regime, but the stated sharpness uses d+1≥2t. This concerns exact representation of a specified symmetric table, not data-dependent approximation or unrestricted lower bounds.

## Universal overlap bound

For m nonempty h-sets with hitting-set number at least m−t, count each point of incidence set S with weight |S|−1. This total overlap mass is mh minus the size of the union. We show that the total is at most t floor(3h/2), by induction on t. With t=0 no common points are allowed. There are two ways to proceed:

1. If all shared points belong to exactly two blocks, take one multigraph edge for each such point. Degrees are at most h; any matching has size at most t, because its points can hit both endpoints and save one choice per edge. [Shannon's multigraph edge-colouring theorem](https://doi.org/10.1002/sapm1949281148) partitions those edges into at most floor(3h/2) matchings. Thus the overlap bound holds.
2. Otherwise choose a point whose incidence set T has size s≥3 and remove its s blocks. A hitting set for the remaining blocks extends with that one point, so the remaining transversal number is at least m−t−1. The allowed savings are therefore t−(s−1), which is nonnegative because the chosen point itself saves s−1. At each point, old overlap minus remaining overlap is the count of removed incidences, less one if that point originally belonged only to removed blocks. The actual chosen point contributes at least one such subtraction. Hence the increase over the remaining overlap is at most sh−1. For h≥2 and s≥3, sh−1≤(s−1)floor(3h/2). Combine with the induction bound.

The [transversal criterion](COORDINATE_KERNEL_OPTIMALITY.md) requires tau≥d+1. If m'≤d+1+t terms are used, m'≥d+1 and the bound gives union at least (d+1)h−(m'−d−1)floor(h/2), which is no smaller than the stated lower bound.

## Sharpness

At m=d+1+t≥3t, use t disjoint weighted triangles, with m−3t further wholly disjoint blocks. In a triangle of three ignored blocks let pairwise intersection sizes be (r,r,r) for h=2r, or (r+1,r,r) with one private point in the short block for h=2r+1. Each triangle has overlap floor(3h/2) and requires two hits instead of three. Thus tau=m−t and the lower bound is attained. This subsumes the earlier one-extra and d≥3 two-extra arguments; the small dense cases remain as treated separately.

A direct small checker exhausts 82,134 distinct block families, sizes 2 through 6, on up to six points; it corroborates the overlap inequality and is not the proof. No Lean certificate or OpenGoat submission.
