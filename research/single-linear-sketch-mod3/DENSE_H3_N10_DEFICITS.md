# Deficit partitions for a 44-triple counterexample on ten vertices

We seek a family of 44 selected triples containing at least one triple from each four-set. From the 30 and 20 lower bounds after deleting one and two vertices, write a(v)=14−d(v) with nonnegative deficits summing to 8. Every degree-14 vertex has exact pair codegrees 4−a(v), since the individual lower bounds sum to its degree counted twice. Thus every deficit is at most 4.

Let H denote the h zero-deficit vertices, L the l positive-deficit vertices. For a vertex of deficit a, its degree is at most binom(l−1,2)+h(4−a): triples touching H each consume at least one exact cross pair. This analytically eliminates the positive-deficit partitions 44, 431, 422, 4211, 41111, 332, 3311, 3221 (each digit is one part). Another analytical exclusion is 32111. The deficit-3 vertex x must be incident to all six possible LLL triples and to five triples each using just one H vertex. Therefore every HHH triple is present to cover its 4-set with x. The 10 HHH triples force 10 HHL triples by exact H-pair codegree and 20 HLL triples by exact H degrees, leaving only 4 LLL slots, not six.

## Exact case 2222

Here h=6 and l=4. Let A,B,C,D be the numbers of triples of types HHH, HHL, HLL and LLL. Counting H degrees and H-pair degrees gives A+D=20; therefore the number of omitted HHH triples equals the number D of selected LLL triples. D is 1–4, because the four low vertices need coverage. For each low vertex x, its exact H-pair incidences sum to 12, equal to its degree; hence the number of HHL triples at x equals its LLL degree.

The included exhaustive Python checker chooses D, one orbit representative of the omitted HHH triples (all 6! permutations of H), and the fixed first D LLL triples (the permutations of L act as the symmetric group on its four triples). Every H pair needs as many HHL labels as the number of omitted HHH triples on that pair. For each assignment at the LLL-degree quotas, the checker completes HLL via a graph on L at each high vertex. The graph degrees come from exact cross codegrees 2 less the HHL usage. It checks all four-set types: HHHH by the retained HHH triples; HHHL by the label assignments on omitted HHH triples; HHLL by the two graph choices and the two possible HHL triples; HLLL by the graph choice or existing LLL; and LLLL since D is positive. No floating-point solver or external certificate is used.

Run `python3 deficit2222.py`. The output is 32 representatives (1, 3, 7, 21 at D=1,2,3,4), 8,080 admissible HHL labellings, and no completion. This is a finite exhaustive check, not a Lean theorem.

## Analytical exclusion of 311111

There are four high vertices. The unique deficit-3 vertex x has codegree 1 to each high vertex. Its HHL triples therefore give a matching of size s in {0,1,2} on the high vertices; it has 4−2s HLL and 7+s LLL triples. At least three LLL triples omit x by the five-vertex covering bound, so D≥10+s. Summing high degrees and high-pair codegrees gives A+D=12. Every HHH triple with none of the matching pairs must be present to cover its 4-set with x. The lower bounds for A are therefore 4, 2 and 0 as s increases. With A≤2−s, only s=2 and A=0 remain.

Now no HLL triple contains x. For an H pair u,v outside its matching, and any other low y, the 4-set {u,v,x,y} can only be covered by {u,v,y}. The five choices of y force codegree at least 5, contradicting the exact 4.

## Exhaustive exclusion of 22211

Write H for the five degree-14 vertices and L for the five vertices with deficits 2,2,2,1,1. Summing degrees and pair incidences in H gives A+D=14, so D is between 4 and 10. For each of these values, the checker enumerates omitted high triples up to all high permutations, and selected low triples up to the permutations preserving the deficit classes. Low four-sets must already be covered. Every H pair uses one more HHL label than the number of omitted HHH triples containing it. For each low vertex x, its HHL quota follows from its full degree, fixed cross-codegrees, and chosen LLL degree: B_x = 5(4−a_x)−(14−a_x)+D_x. The remaining HLL links are completed by exact degree and 4-set checks, as in 2222.

A safe additional pruning check uses an H pair u,v with assigned label set S. For each x outside S, its remaining HLL degrees at u and v must sum to at least |L\S|−1, because the two link graphs must cover every edge from x to the other vertices of L\S. The current degree capacity is an upper bound until all HHL assignments are made, so a failed capacity inequality can never recover.

Run `python3 deficit22211.py`, or supply any subset of 4 5 6 7 8 9 10 as arguments. The high/low orbit counts at D=4..10 are 1×18, 1×27, 2×26, 4×18, 6×8, 6×3, 6×1. The finished exact runs found no full completion. This is a finite integer search, not a Lean theorem.

## Exhaustive exclusion of 11111111

There are two high vertices and eight low ones. The high pair has exact codegree 4; call its four labels S. Counting high degrees gives ten HLL triples at each high and twenty LLL triples in all. A low vertex has degree 7+[x in S] in the LLL cover and degree 3−[x in S] in each high's HLL link graph.

The checker fixes one member of S at position 7 and enumerates its eight-edge low link up to permutations of the other three members of S and the four low vertices outside S. The other seven vertices require 12 selected triples with the remaining degree vector, and every independent triple in the link of vertex 7 must be selected. To cover each currently uncovered four-set the branch chooses a covering triple, excluding earlier alternatives in the subsequent branches; if every four-set is already covered it considers any remaining triple to finish the degree-constrained 12-triple set. Degree and remaining-size pruning are just integer checks. This recovers every eligible 20-triple LLL cover up to the stated symmetry.

Then enumerate the possible high HLL links with exactly the vector 3−[x in S]. A link is admissible for a given LLL cover if every independent triple is among that cover's triples. Two admissible links finish the 44-triple cover iff their union contains every pair of low vertices outside S, since pairs involving S are already covered by an HHL triangle. These constraints cover all four-set types and both high links are allowed to be equal.

Run `g++ -O3 -std=c++17 deficit11111111.cpp -o check && ./check`. The search finished: 6,057 candidate link graphs, 1,964 low-link orbits, 96,607 exact search states, 15 eligible LLL covers and four admissible (cover, single high link) pairs, none giving two links that meet all requirements. A low-only degree match exists, so it would be incorrect to exclude the profile from the 20-triple subproblem alone. No floating-point solver or Lean verification is used.

## The final two profiles: 2111111 and 221111

For a fixed high/low partition, every original high–high pair has exact codegree 4; every high–low pair has exact codegree c(x)=4−a(x). Fix the pattern A of high-only triples. When there are three or four highs, up to permuting them only the cardinality A matters (for four highs the HHH triples are complements of single highs). On each high pair choose exactly 4 minus its HHH contribution as distinct low HHL labels. A symmetry reduction can normalize the first pair's label set within each low deficit class. This preserves all inequalities and graph roles.

For each high vertex v with HHL label-incidence count b_v(x), its HLL link is any simple graph on the low vertices of exact degree c(x)−b_v(x). For each pair u,v the union of their HLL links must cover the complete graph on the low vertices not among their HHL labels. For a missed HHH triangle the union of its three HHL label sets must cover all lows. All these conditions are tested; the partial codegree inequality is used as a safe early prune in 221111. The complement of each high-link graph's edges dictates which low triples are independent, and every such triple must be selected as LLL. Now the low-only exact covering instance uses:
- D = 44 − 14h + 4 binom(h,2) − A selected triples on the l low vertices;
- degree 10 + c(x) − h c(x) + total HHL labels at x;
- all forced independent triples; and
- every low four-set covered.

The same uncovered-four-set branching as above finishes the enumeration. Run `g++ -O3 -std=c++17 deficit2111111.cpp -o check && ./check`, then repeat with `deficit221111.cpp`. For 2111111, A=0 yields no four-set-compatible HLL link tuple; A=1 leaves 73 tuples and 137 low DFS states, without a cover. For 221111 at A=0,1,2,3,4 the HHL enumerator respectively completes 86,896 / 77,828 / 48,390 / 16,762 / 120,561 feasible partial-filter labelings. Only 13 HLL tuples survive (all at A=0), and no low cover exists. These are exact finite checks: no numerical solver or unproven symmetry claim.

## Literature cross-check and scope

This exact numerical value is known, not a novelty claim. [Chung and Lu, JCTA 87 (1999), p. 382](https://people.math.sc.edu/lu/papers/turan.pdf#page=2) state the exact small-size verification through 13 vertices and give the tetrahedron-free maximum formula, citing Spencer. Taking complements gives covering minima of 45, 63, 84 and 112 on 10, 11, 12 and 13 vertices respectively. The repository's contribution here is an independently reproducible, specialised integer exhaustion for n=10; any weaker deletion-only intervals for 11–13 in working notes are not the published state of the problem.

## Result

All 15 positive-deficit profiles of total 8 with largest entry at most 4 are excluded. There is therefore no 44-triple cover, and padding rules out every smaller size. The cyclic three-part 45-triple construction gives **T(10,4,3)=45**. This exact finite result is not a Lean theorem and has not been submitted to OpenGoat.
