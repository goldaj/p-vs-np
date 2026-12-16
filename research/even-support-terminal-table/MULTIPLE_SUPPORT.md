# Supports of size divisible by d: extension to d=3,4

The hidden nonempty support has cardinality divisible by d, the query returns one chosen coordinate, and at most e replies can lie. For N≥2d, d in {3,4}, and 0≤e≤9, the exact worst-case deterministic count is

    N(1+floor(e/d)) − d + 2(e mod d).

The result combines a general upper bound (any d≥2) with a mathematically justified bounded exhaustive certificate for these two d and ten e. This is not a Lean theorem, an OpenGoat verdict, or a claim for all d,e.

Upper bound. Use the same score w_i=zeros−ones and l=total ones. Query a minimum; every other score is nonnegative, and these N−1 scores remain at spread at most one. Let their minimum be a; let h have value a+1, and δ=max(0,h−(N−1−d)). The least cost of a candidate avoiding the minimum is l+da+δ, since the d cheapest other coordinates are optimal among all positive cardinalities divisible by d. If still uncertified, a≤floor(e/d), and the number of probes q=sum(w)+2l is at most (N−2d)a+h−2δ+2e. The inequality h−2δ≤N−1−d proves the bound.

Lower certificate. Set r=1+floor(e/d), s=e mod d and q=Nr−d+2s−1. If l+w2+...+w_(d+1)≤e, all d-subsets of the cheapest d+1 coordinates survive, with empty intersection. Give the player optimistic immediate success when this obstruction fails. The program enumerates the all-zero terminal states of sum q with w2+...+w_(d+1)>e, walks back K slots and keeps predecessors only if the exact optimistic game can win within the remaining slots. A retained predecessor must allow some score query that succeeds for both replies. Success on an earlier all-zero prefix persists on padded zero continuations. The program finds no retained candidate after at most K=2(r+s).

Why this tests all larger N. Any terminal profile has b=w_(d+1)≥r. If b≥r+1, its sum is at least (N−d)b+max(0,e+1−b), increasing in b for N≥2d. At r+1 even the weaker bound (N−d)(r+1)+(e−r) exceeds q when N≥d+r+s. Therefore the bulk is r. The minimum terminal sum for b=r is Nr−r−d+s+1; the slack is r+s−2 (negative slack means no profile). The first d coordinates and at most slack further coordinates can differ from r. Following up to K reverse and K future steps adds at most 2K exceptions. At N0=max(2d,d+r+s,2d+1+max(0,slack)+2K) at least d+1 bulk copies remain in every such state, so removing surplus copies preserves the d+1 smallest values, legal distinct-score queries, reply transitions, and the terminal test. Adding or removing copies thus maps the initial terminal sets bijectively and commutes with the bounded recurrence. All dimensions below N0 down to 2d are checked directly.

Run `node multi-certificate.mjs`: 312 triples (d,e,N) checked, no candidate retained. [Expected output](multi-certificate.json).
