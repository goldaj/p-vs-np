# The 9×5 openings after deleting point zero in AG(2,5)

[OpenGoat survey](https://opengoat.com/c/pnp/t/1ba59dab52b4) · [reproducer](survey.mjs) · [raw observed output](survey.json). This classifies the opening orbits without assuming the other rectangles are maximal. It also narrows the completion search, but does **not** prove the global ten-loss claim or exhibit a 13-rectangle cover.

**Follow-up:** [all-area-45 impossibility](ALL_AREA_45.md). It excludes all six relaxed all-45 profiles discussed below, while the variable-area case remains open.

## Exact orbit classification

A five-line set allows the points not incident to it, minus deleted row zero. There are 7,920 line sets allowing precisely nine rows and 360 allowing ten. So there are 7,920 + 360×10 = **11,520** legal rectangles of shape 9×5. Notice that a 9×5 opening need not be row-closed.

The 480 permutations induced by GL(2,5) form the full row-zero-preserving point/line incidence group. To see the reverse inclusion, a collineation preserves disjointness of lines, hence parallel classes. After composing with a linear map it fixes a chosen basis. Intersections of lines parallel to the coordinate axes then give the form (x,y)↦(φ(x),ψ(y)); the diagonal gives φ=ψ, and its parallel translates give additivity of φ. Fixing 1 makes φ the identity on the prime field. The script constructs all GL actions and checks the incidence isomorphism to the official mask table (matching all 30 incidence columns through the explicit point correspondence).

The action has **28 orbits**: 20 of size 480 and eight of size 240, with representatives below in official bit numbering. Grouped by number of opening lines incident to the deleted point, the orbit counts are 1, 11, 15, 1 for 0, 1, 2, 3 respectively.

| Orbit | Official row mask | Official column mask | Size | Lines through point zero |
|---:|---:|---:|---:|---:|
| 1 | 664476 | 538968099 | 480 | 2 |
| 2 | 680348 | 536936483 | 480 | 2 |
| 3 | 12608404 | 268443683 | 480 | 2 |
| 4 | 29381388 | 268959811 | 480 | 1 |
| 5 | 29754132 | 134225987 | 480 | 1 |
| 6 | 15231616 | 50333729 | 240 | 3 |
| 7 | 27546 | 809500705 | 480 | 2 |
| 8 | 747548 | 604045345 | 240 | 2 |
| 9 | 674446 | 553664545 | 480 | 2 |
| 10 | 682510 | 554172449 | 480 | 2 |
| 11 | 215946 | 541081633 | 480 | 2 |
| 12 | 224144 | 541073441 | 480 | 2 |
| 13 | 224018 | 541073441 | 480 | 2 |
| 14 | 215954 | 541073441 | 480 | 2 |
| 15 | 223890 | 541073441 | 240 | 2 |
| 16 | 158610 | 541073441 | 480 | 2 |
| 17 | 222098 | 541073441 | 240 | 2 |
| 18 | 223640 | 541130785 | 240 | 2 |
| 19 | 29819472 | 134226113 | 480 | 1 |
| 20 | 20992844 | 268960321 | 240 | 1 |
| 21 | 475988 | 545267777 | 480 | 1 |
| 22 | 482056 | 541081665 | 480 | 1 |
| 23 | 416536 | 541196353 | 480 | 1 |
| 24 | 6314776 | 272760897 | 480 | 1 |
| 25 | 14703128 | 268568641 | 480 | 1 |
| 26 | 14699096 | 268568641 | 480 | 1 |
| 27 | 12606040 | 268568641 | 240 | 1 |
| 28 | 415524 | 545275970 | 240 | 0 |

## A rigorous partial obstruction and surviving relaxed profiles

There are 576 off-zero allowed cells. In any complete 13-slot cover with area at most 45 per slot, the sum of area deficits from 45 plus the duplicate incidences (one per occurrence after the first in a cell) is 585−576=9.

The only factorizations of 45 that can legally occur off zero are 3×15, 5×9 and 9×5: a single row/column cannot reach area 45, and enumeration exhibits all three remaining shapes. For these all-45 profiles, the dynamic program assigns each row a multiset of available widths with load at least 24, and each column a multiset of heights with load at least 19 (20 for the six lines through zero). It matches the total multiplicities of each shape's row and column incidences; on the nine opening rows and five opening columns, at least one incident 9×5 box is compulsory. This is a degree relaxation: it does not demand that both sides come from the same rectangles, or enforce point-line nonincidence outside the fixed opening. It tests each of the 91 profiles of the form (x,y,z) with x+y+z=13, z≥1. Exactly 27 pass the row margin; exactly six pass both margins for each of the four opening types: **(2,5,6), (3,5,5), (3,6,4), (4,5,4), (4,6,3), (5,5,3)**, respectively in the order (3×15, 5×9, 9×5). The output contains replayable margin witnesses.

There is an additional geometric restriction that applies even to profiles with smaller-area boxes. Off zero there are 1,760 distinct 3×15 boxes. The script scans every pair: with exactly one common row, the minimum number of common columns is seven; with two common rows, it is eleven. Thus two chosen 3×15 boxes cannot share two rows under a nine-loss budget, and there is at most one pair sharing a row. To count the second restriction correctly even if three boxes meet in a cell, select two distinct overlapping pairs of slots. These two edges form a forest. In every cell the number of these edges whose endpoints cover it is at most the number of covers minus one if covered. Summing forces at least 7+7=14 duplicate incidences. In particular at most one row can be incident to two 3×15 boxes, and none to three. Repeated slots also exceed the budget.

The six surviving profiles are for the simpler degree relaxation before this geometric pair filter. Smaller-area profiles, exact placement, and the ten-loss bound remain open in this report.

## Reproduce

Run `node survey.mjs > survey.json`. Bitset enumeration, exact integer dynamic programming and coordinate permutations only. This is an analytic and computational survey, not a Lean certificate.
