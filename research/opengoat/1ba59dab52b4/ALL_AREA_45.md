# No all-area-45 completion with a 9×5 opening

**Scoped exclusion following the [registered orbit survey](README.md).** Thirteen area-45 boxes cannot cover the off-zero grid when one is 9×5. This does not exclude area profiles containing a smaller box. The earlier six survivors were degree margins, not geometric covers; the additional geometric facts below remove all six in the all-45 case.

## Exact row geometry

A 3×15 rectangle's three points form a noncollinear triangle. Three collinear points meet 16 lines (count their common line once); a noncollinear triple meets 15. Therefore all 15 available columns must be used.

* Two 3×15 slots cannot share a row in a cover with budget at most nine. If they share one, their common columns on that row number at least seven. The two boxes leave an allowed cell uncovered on the row, so a third box must touch it. In the all-45 case a third box has width at least five, causing excess at least 11 on the row. For variable areas, width at least four already causes excess at least ten; if the third box has width at most three, its area is strictly less than 45 and the combined deficit and row excess exceed nine (width three has at most 39 cells in this table; width two at most 38; width one at most 20). Thus the disjoint-row rule also holds for variable areas with this same loss budget.
* A row p of a 3×15 triangle {p,q,r} cannot have exact load 24 in the all-45 case. Disjointness leaves 15+9b+5c=24, so b=1,c=0. The width-nine box's columns must be the nine lines avoiding p but meeting q or r. Any candidate point s distinct from p fails: if s is not on pq, then line sq is in those nine columns; if s is on pq, line sr is in them (q and r can also be excluded by either such line). Thus their only eligible point is p, not five points. This disjointness and exact-load rule are sufficient below.

## Exclude the all-45 profiles

Let (x,y,z) count slots with shapes (3×15,5×9,9×5). The 24 retained rows each have 24 allowed cells, and the total row excess is 9. There are exactly 3x distinct triangle rows, each costing at least one excess, so x≥4 is impossible.

* x=3: all nine triangle rows use the entire excess. Each has load 25 (15+5+5). Each remaining row has exact load 24 (9+5+5+5). Only 15 incidences with width-nine rectangles occur, whereas both surviving profiles require at least 25.
* x=2: each of the six triangle rows must have load 25. Its next attainable load is 29, and one such row plus five load-25 rows would use ten excess. The other eighteen rows have at most three excess in total. The only possible loads from 24 to 27 with widths five and nine are 24, 25 and 27; they use one, zero and three width-nine hits, respectively. At most one takes load 27, so they contribute at most 20 width-nine incidences versus the 25 required.

This eliminates all six originally surviving profiles. Reproduce independently with [all-45.mjs](all-45.mjs): adding the two row restrictions to the prior integer margin DP changes 27 row-feasible / six jointly feasible profiles to 10 row-feasible / zero jointly feasible for each of the four opening types. The argument and integer replay are not a full Lean formalization.

## Boundary for variable-area profiles

In an exact-load triangle row, the nine remaining columns must partition among boxes. Width one costs >9 by itself. Width two costs ≥7 and pairs with width seven (which costs ≥3), or with at least two other parts that together cost >2. The only remaining possibilities within nine deficit are 3+6 and 4+5; the single width-nine option is geometrically impossible as above. [variable-row.mjs](variable-row.mjs) enumerates both partitions over every one of the 5,280 (triangle, designated vertex) cases in official numbering. For each part, maximize its allowable row count subject to the 45 area cap; shown are the joint minimum deficit bounds for each partition type, allowing different optimizers.

| Minimum total deficit for a 3+6 split | Minimum total deficit for a 4+5 split | Cases |
|---:|---:|---:|
| 9 | 5 | 2,880 |
| 12 | 6 | 240 |
| 12 | 9 | 1,440 |
| 15 | 10 | 720 |

In particular if the global area deficit is ≤4, every 3×15 row still costs ≥1 duplicate, giving the pruning condition `3x + deficit ≤ 9`. This is a necessary bound, not a certificate for the remaining variable-area profiles. The equality tests for the two complementary boxes ignore all other rectangles, so they cannot prove that a table entry is globally feasible.

## Total area deficit one is also excluded

By the two-rectangle complement census above, a triangle row cannot have exact load 24 with only one unit of global area deficit. The one smaller slot must have area 44, of shape 4×11 or 11×4 (all other factor pairs exceed the grid or its row/column degree). The available duplicate budget is eight; disjoint triangle rows needing excess give x≤2. [deficit-one.mjs](deficit-one.mjs) enumerates the 66 shape profiles meeting those restrictions and containing our 9×5 opening. Its integer row DP enforces at most one triangle hit per row and excludes exact load on triangle rows; nine profiles pass. Its column DP includes the known opening on five columns and all four possible counts of those columns through zero; no profile passes both margins. This rules out total deficit one using necessary conditions, not a geometry relaxant's survival test. Deficits two and greater are unproved by this check.

## Total deficit two is excluded; four deficit-three and one deficit-four margins survive

For total deficit at most four, the only smaller-area shapes possible are 4×11 and 11×4 (deficit one), or 3×14, 6×7 and 7×6 (deficit three). This follows by factoring areas 41–44 and bounding row/column counts; area 41 and 43 are prime and cannot fit any permitted shore. The exact [integer DP](deficits-two-four.mjs) enforces disjoint triangle rows and the geometric exact-load exclusion (it applies to the whole range because adding complementary boxes on any triangle row costs at least five deficit). It also fixes the opening incidence on rows and columns as above.

| Total deficit | Shape profiles tested | Row feasible | Joint margins feasible |
|---:|---:|---:|---:|
| 2 | 90 | 10 | 0 |
| 3 | 207 | 26 | 4 |
| 4 | 211 | 16 | 1 |

For deficit three the survivors use (i) six slots of each 5×9 and 9×5 plus one 7×6 or 6×7; or (ii) counts (1,4,5) or (2,3,5) of (3×15,5×9,9×5) plus two 4×11 and one 11×4. For deficit four the sole survivor uses six 5×9, five 9×5, one 4×11, and one 7×6. These survive all four choices of how many opening lines pass through zero only as marginal loads, not actual covers.

[Lean helper](TwoEdgeLoss.lean): `sharedSum` and `disjointSum` were checked in the local official image with standard axioms only. They formalize that two selected overlap edges contribute at least the sum of their overlap sizes to duplicate incidences, even in a multiply covered cell. They do not check the geometric enumerations or prove the complete 13-slot theorem.
