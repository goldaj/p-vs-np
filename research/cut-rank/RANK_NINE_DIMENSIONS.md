# Rank nine: a dimension reduction, not an exact maximum

A leaf-free C4-free subcubic binary crossing matrix of rank nine with at least 46 ones must be 16 by 16 after zero rows/columns are ignored. The exact maximum is 45, as shown by the finite closure below.

Work on one side at a time. At least 16 columns are needed by degree three. Their restrictions to any row basis are distinct, since equal full columns of degree at least two yield a 4-cycle, and restrictions determine full columns. Total label weight is at most 27, and at most nine labels are singletons. Consequently at most 18 columns can occur, and with 17 there must be at least seven singleton labels.

- **Nine singletons.** In any extra row of basis coefficient set S, a hit in a shared column is impossible: it would hit a basis row in that column and again at the corresponding singleton chosen from S. Thus at most 27 basis incidences plus 18 additional singleton incidences, giving 45. This also handles 18 columns, which force nine singletons.
- **Eight singletons.** In the [charging proof](https://github.com/goldaj/p-vs-np/commit/44adb0bef18925c4a7b91af7bb4b18e8e021d0cf), p=8 and q=1 imply E≤44.5+x/2−t. For E≥46, x=3 and t=0; the sole private-less row is saturated, and g=0 since all private-less rows are saturated. Its three high neighbors have just one high link each. Each high column must have its third row with that sole private-less coordinate and the other two private neighbors selected, to avoid two hits in the saturated basis row; no additional private coordinate is possible by degree three. The three resulting rows force any extra shared incidence among those neighbors to be common to all three (otherwise it survives in at least one pair). Thus the basis rows and three extra rows form an isolated rank-four block: the high and private columns are saturated, and any extra row with a nonzero coefficient in that block would hit one of them. A disconnected rank-nine matrix has at most 45 by rank additivity with the exact maxima through rank eight, so this configuration cannot exceed 45 either.
- **Seven singletons and 17 columns.** Weight budget forces exactly ten weight-two labels and all basis rows of degree three. These labels give a simple auxiliary graph of degrees 2⁷,3². The two odd-degree vertices lie in the same component. After suppressing paths through degree-two vertices, their component consists of three paths between the two vertices or two cycles joined by a path. Other components are cycles. The [exact enumerator](rank9_seventeen_singles7.js) generates the 20 simple possibilities up to the path and cycle lengths, enumerates all nonzero row coefficient sets and checks the pair and column-degree constraints for extensions. It gives maximum 33 in this class.

Transpose to repeat on the other side. With 16 vertices per side, E=46 requires two degree-two vertices on each side, while E=47 requires one. The argument does not exclude either of those dimensions and was not checked in Lean or submitted as an OpenGoat result.

## Refinement: seven singleton labels in any counterexample basis

For 16 columns the label weight argument gives at least five singletons. The eight- and nine-singleton proofs above apply to any column count. We can also exclude five and six:

| Singletons | Shared label structure | Completed finite upper bound |
|---|---|---:|
| 5 | 11 weight-two labels; every basis row full | 36 exact for this class (38 before extension constraints) |
| 6 | 10 weight-two labels, one basis deficiency | 38 if deficiency is nonprivate; 41 if private |
| 6 | Nine weight-two and one weight-three label, full basis rows | 39 when the triple is entirely nonprivate, 42 otherwise |

For five singletons the weight-two graph has four cubic and five degree-two vertices. [Exact code](rank9_sixteen_p5.js) suppresses degree-two paths, enumerates 47 labeled core multigraphs with possible pure cycles, and runs an exact extension test on 826 valid templates. Labels are lifted to distinct basis incidence columns; the row extension checks both the pairwise overlap and full column capacity.

For six singletons, the [exact support enumerator](rank9_sixteen_p6.js) uses the entire row-basis weight budget. There are two types for a single missing basis incidence and four types for the unique triple, determined by its number of private coordinates. It enumerates all simple weight-two graphs with the required residual degrees and rejects pairs inside the triple (which would supply two shared incidences). Counts by profile are 43,197 / 24,555 / 10,650 / 9,555 / 7,206 / 4,689. The upper bound sums the weights of all individually legal extra rows, even if they cannot coexist; including that superset is safe. Every profile completed below 46.

Every row basis in a hypothetical 16-by-16 counterexample therefore exposes exactly seven singleton columns, and the same holds after transposition. The remaining seven-singleton case is resolved in the final section below. Code and finite results are not Lean or platform verdicts.

## Closure: seven singletons

The other nine labels spend at least 18 incidences, for 25 overall. Relative to the full budget of 27, excess label weights and basis-row degree deficiencies add to two. Since rows are leaf-free, every deficiency is at most one. Thus the four cases below exhaust the possibilities. The heavy-column and deficiency placements are canonicalized under permutations within the two nonprivate and seven private coordinates; the two triples can be interchanged. For each placement, enumerate the residual simple weight-two graph, forbidding each pair already used by a heavy column. For each support, test all nonzero coefficient subsets other than the basis, retaining only row weight two or three with pairwise intersection at most one with each basis row.

| Case | Canonical profiles | Supports | Upper bound including all individually legal extra rows | Max extra types |
|---|---:|---:|---:|---:|
| Two deficiencies, no heavy label | 3 | 57,038 | 37 | 4 |
| One deficiency and one triple | 10 | 32,760 | 41 | 5 |
| One quadruple | 3 | 6,156 | 42 | 5 |
| Two triples | 10 | 7,362 | 42 | 5 |

[The enumerator](rank9_sixteen_p7.js) completed all 103,316 supports without a node cutoff. The upper bound ignores whether extra types can coexist, so it remains valid. No profile can furnish 46 edges. Two disjoint Fano blocks and a disjoint 3-star attain 42+3=45 at rank 4+4+1=9. Thus **45 is exact** for rank nine in the C4-free subcubic fixed-matrix class. This is a finite combinatorial certificate, not a Lean theorem, an OpenGoat verdict, or a general circuit lower bound.
