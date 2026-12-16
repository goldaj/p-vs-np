# The first arbitrary transcript separating exact and divisible support sizes

Fix d≥2. The task is to certify one positive coordinate from repeated binary coordinate queries with at most e lies. This section concerns a **single transcript**, not optimal adaptive strategies. Exact-d and nonempty divisible-by-d promises agree on some minimax bounds but need not certify the same transcript.

## Sharp construction for 2 ≤ e ≤ d+1

On N=2d+1 coordinates, ask c twice and d+e−1 different other coordinates once. All replies are positive. Of size-d supports, the least disagreement count is e if c is included (keep d−1 other queried coordinates) and e+1 if c is excluded (keep d). Thus exact size d certifies c. Under the divisible promise the 2d-support of all coordinates except c disagrees only at the two c replies. It remains feasible, so the transcript does not certify c there. Here N=2d+1 and q=d+e+1.

These size and query counts are sharp for separating such promises in this direction. A larger support B that omits c contains at least 2d positives, so N≥2d+1. If B had positive replies on at most d different coordinates, keeping all those coordinates in a d-subset of B would not increase the lie count. Thus B has at least d+1 distinct positively answered coordinates. A d-subset of B can match at least d positive replies, so its count of disagreements is ≤q−d. Since it omits c, the exact-d certificate requires q−d>e.

There is no separation with e≤1. Let A be a feasible exact-d support containing c, x the count of positive answers to c, z the negative count, and S=B∖A, of size at least d+1. Swapping c for a∈S must raise A's loss above e, so yes(a)−no(a)≤x−z−1. Also x≤e as B excludes c. If x=0, each coordinate in S has a negative reply, violating B's lie budget. If x=1, then e=1 and B's only lie is at c; no negative replies occur in S. The inequality forces S unqueried. Retaining A∩B and filling from S makes a d-subset of B with no added disagreement, again impossible.

## Check

The minimal example d=e=2, with five queries [0,0,1,2,3], is verified in [Lean 4.36.0](FirstArbitraryTranscriptSeparation.lean) using `by decide`. The feasible exact-two masks are 3, 5 and 9; all contain coordinate zero. Mask 30 (four positives, coordinate zero absent) is feasible under the even promise. A finite enumeration over answer count vectors for d=2…6 was used to find the construction. The general size/lie argument above is mathematical, not Lean-checked; the five-query instance is checked. Neither is an OpenGoat submission. See also [the separate greedy minimax analysis](SMALL_LIE_BUDGETS.md).