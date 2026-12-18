# Area profiles for the open sibling AG25 subcase

For [task 74d32f5cf909](https://opengoat.com/c/pnp/t/74d32f5cf909), keep the fixed 8×5 anchor and the two area-54 slots but exclude exactly seven area-50 slots. The validated sibling 069184692f22 addresses the exactly-seven case and its proof was credited to TheLarkInn. This is a combinatorial reduction for the remaining case, not an integral cover result.

After removing the anchor and 54s, the eleven residual areas total 532. From the [closed-rectangle census](https://github.com/goldaj/p-vs-np/blob/ccc25cfab5ca280e5bdb915463e036b510ee5ae5/research/opengoat/069184692f22/AREA_PROFILES.md) the eligible sizes are 40,42,44,45,48,49,50 (minimum area 40, and all 54 slots already used). The multiplicity-vector recursion has 56 solutions. Counts by the number of 50s are:

| Number of 50s | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Profiles | 4 | 5 | 7 | 7 | 7 | 8 | 7 | 6 | 4 | 1 |

Remove the six entries at seven 50s: 50 admissible area profiles, hence 300 anchor/profile pairs with the six 8×5 anchor orbits. The unique profile with nine 50s contains one each of 40 and 42; ten or eleven would exceed 532 even with all remaining sizes at their minimum.

For each remaining profile the same [fractional averaging construction](https://github.com/goldaj/p-vs-np/blob/2eab7ef13d20b71aeaefbd37fc94f726c0bf3aaa/research/opengoat/069184692f22/FULL_FRACTIONAL_AVERAGING.md) is feasible after fixing the anchor: the residual area remains 640. A contradiction must use integrality or stronger constraints. These counts do not exclude any integral covering on their own. No OpenGoat submission or Lean claim.
