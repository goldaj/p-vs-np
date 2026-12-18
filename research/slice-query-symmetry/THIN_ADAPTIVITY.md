# Adaptive depth on every slice of the distinct-coordinate tree

Use the [same complete depth-d tree](DEPTH_EXTREMAL.md), d≥4, N=2^d, with one distinct input at each internal node and one spare. Let w=min(W,N−W). Its deterministic adaptive depth is **0 at w=0, 1 at w=1, and d for every w≥2**. The previous note already gives the exact fixed-query cost on every slice.

## Thin-slice lower bound

Work first with W≤N/2. Let b₀ be the terminal bit on the all-left path, a_j its d−1 nonterminal queries, and b_j the terminal bit on the path with the sole right turn at a_j. The d sets {b₀} and {a_j,b_j} are disjoint. Making one of these sets all ones, and the other bits of its route zero, produces output 1. 

Answer zero to the first d−1 distinct reads of any proposed adaptive strategy. At least one of the d positive supports is untouched. Its positive witness can be completed to weight W by adding ones off its path and off the queried coordinates. A negative witness instead sets the complete all-left route including b₀ to zero and adds W ones elsewhere. Each prescription, including the zero-answer transcript, covers at most 2d−1 positions. Since N−W≥N/2≥2d and W≥2, both completions exist regardless of which coordinates the strategy chose. Thus a deterministic strategy cannot stop on that transcript at depth less than d, and following the original tree proves the upper bound. When W=1, only the b₀ singleton yields output 1; when W=0, the function is constant. Complement the input and mirror tree positions to obtain the high-weight versions.

Constructed both witnesses explicitly on 6,000 deterministic zero transcripts across d=4,5,6 and 2≤W≤N/2; all passed. This witness proof is not an exhaustive adaptive simulation.

## Randomized fixed-query lower bound

Suppose a≥2 coordinates are pairwise separated by label-changing swaps inside the promise. A randomized nonadaptive algorithm of worst-case error ε uses a query set chosen independently of the input. Couple its runs on the two witnesses for each swap by using the same random seed. If neither swapped bit is examined, their transcripts and outputs coincide, so the two error probabilities sum to at least the probability of missing that pair. Each pair is missed with probability at most 2ε. If K is the number of these a coordinates queried, summing gives E[(a−K)(a−K−1)]≤2ε a(a−1). Jensen gives

`E K ≥ a − (1 + sqrt(1 + 8 ε a(a−1)))/2.`

For middle slices of the complete tree, a=N including the spare. Thus fixed randomized queries at error 1/3 need a constant fraction of N in expectation, while the adaptive algorithm still uses exactly d deterministic reads. On thin slices one may take all active singleton coordinates and one inactive representative. The bound is worst-case over inputs, not the uniform-slice Bayes estimate, and says nothing about adaptively chosen query sets.

Analytic proof and witness regression, not Lean certification or a platform contribution.
