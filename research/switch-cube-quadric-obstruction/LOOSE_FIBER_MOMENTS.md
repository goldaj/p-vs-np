# Loose projective fibers: one or two spare pieces

For m phase bins, let c_j be the number of pieces assigned to bin j at a fixed fiber. These local tests do not check consistency of choices across fibers.

* With m+1 pieces, coverage is equivalent to exactly one unordered same-bin pair. Full coverage gives a single double. If h≥1 bins are empty, there are h+1 extras above one in the occupied bins, so there are at least h+1 same-bin pairs.
* With m+2 pieces, coverage is equivalent to (sum c_j², sum c_j³) being either (m+6,m+14) or (m+8,m+26). These correspond to two doubles and one triple, respectively. If h≥1 bins are empty, there are h+2 extra pieces. The square sum is at least m−h+3(h+2)=m+6+2h. The only possible match is h=1 with square sum m+8. Equality forces all three extras to occupy separate bins, which gives cubic sum m+20 and fails the test.

The cubic statistic is genuinely needed in the second case if one otherwise only keeps the checksum and Fourier magnitudes. With m=4 the profiles (3,1,1,1) and (2,0,2,2) both sum to six, have checksum 2 modulo four, and have squared Fourier magnitudes (36,4,4,4). The first covers everything and the second leaves a hole. Both have three same-bin pairs. Here the discrepancy is purely local: it does not imply either profile is attained by a particular finite-field layout.

Exhaustive numerical comparison for every composition of m+2 into m bins for m=2,…,9 agreed with the two-moment criterion (101,762 profiles). This is an analytic local statement supported by enumeration, not a Lean or platform verification.
