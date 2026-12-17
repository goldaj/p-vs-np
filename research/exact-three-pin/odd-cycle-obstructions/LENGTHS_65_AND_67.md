# Odd cyclic lengths 65 and 67

Exact minima for width-four cyclic pin covers are **195** and **201**. The unchanged odd 3n construction gives the upper bounds.

| Length | Offset triple classes | Short-cycle exclusions | Excluded before extra explicit cycles |
|---:|---:|---:|---:|
| 65 | 893 | 147 | 892 |
| 67 | 694 | 104 | 693 |

The only remaining triple at each length is D=(1,2,3). At n=65 its possible positive shapes were (0,2,5,8) and (0,2,59,62); at n=67 only (0,2,5,8). Each is excluded by a concrete monotone directed cycle. Take the starting vertex zero and the exact increasing vertex sequences in the [updated checker](https://github.com/goldaj/p-vs-np/commit/e4c353cca7d5aa4a23b5bbc8d58d3c8a19bdc81e). Consecutive differences, including wraparound, belong to D. Direct translation checks show the corresponding shape is absent; the checker validates the cycles and intersects their shape sets.

No claim for unrestricted CNF, other lengths, or Lean validation. This is not a site submission.
