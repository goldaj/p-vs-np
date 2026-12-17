# Two maximal rectangles through H with 48 cells away from H

[OpenGoat 747d64970015](https://opengoat.com/c/pnp/t/747d64970015): **1,475 labeled unordered pairs in 13 orbits**. Both pairs containing the bare H column occur in the orbit list (two orbits, with 300 labeled pairs in total).

Coordinates are over F5; H is y=0. Row bit i represents (i mod 5, 1+floor(i/5)). Column bit 5m+b represents y=mx+b; bit 25+a represents x=a. The bare H column is row mask 1048575 and column mask 1. The lexicographically least sorted pair of row masks names each orbit.

| Row masks | Column masks | Dimensions | Orbit size |
|---|---|---|---:|
| 3238, 1048575 | 808977489, 1 | 6×9 + 20×1 | 200 |
| 33825, 1014750 | 1007715361, 33554433 | 4×9 + 16×2 | 25 |
| 36007, 1014750 | 806355969, 33554433 | 8×5 + 16×2 | 400 |
| 36624, 1048575 | 138613857, 1 | 6×9 + 20×1 | 100 |
| 40392, 1013623 | 543166465, 16777217 | 8×5 + 16×2 | 100 |
| 101475, 947100 | 939524097, 100663297 | 8×4 + 12×3 | 50 |
| 101574, 980925 | 807534593, 67108865 | 8×5 + 16×2 | 200 |
| 103587, 1014750 | 805340161, 33554433 | 8×5 + 16×2 | 200 |
| 103729, 944846 | 33825, 34603009 | 8×4 + 12×3 | 50 |
| 236775, 845625 | 805306369, 201326593 | 12×3 + 12×3 | 50 |
| 236775, 879450 | 805306369, 167772161 | 12×3 + 12×3 | 25 |
| 241070, 842457 | 536870977, 266241 | 12×3 + 12×3 | 50 |
| 241070, 881269 | 536870977, 17039361 | 12×3 + 12×3 | 25 |

## Exhaustion certificate

For every nonempty subset of the 20 points outside H, take all lines avoiding those points, then all points avoiding those lines. This produces a maximal nonincidence rectangle through H, and seeding by the row set of any maximal rectangle recovers it. The distinct closures number 78,985. For each row set A, the second row set must be the complement of A union a subset of A. Enumerate these, look up their maximal closures, and require the second row mask to be greater than the first to count unordered pairs once. In particular disjoint and overlapping first/second rows are both included. With column sets C,D, test the exact number of cells outside H:
`|A|(|C|-1)+|B|(|D|-1)-|A∩B|(|C∩D|-1)=48`.

Apply all 400 affine maps stabilizing this H, namely (x,y)→(ax+by+c,dy) with a,d nonzero and b,c arbitrary. The column sets are recovered from the transformed row masks by uniqueness of the closure. The checker verifies every image is admissible, every orbit is disjoint from subsequent orbits, each orbit size divides 400, and every pair is counted. Orbit sizes split within multiple dimension types, so dimensions alone do not classify the pairs. For example, the two 6×9 rectangles paired with the bare column have different sorted point counts on the five lines parallel to H: (0,0,2,2,2) for row mask 3238, versus (0,1,1,2,2) for row mask 36624. A stabilizer of H permutes those five lines, so these orbits already have a simple separating invariant. This is an exact finite verification, not a Lean theorem.

[Standalone checker](audit.js).
