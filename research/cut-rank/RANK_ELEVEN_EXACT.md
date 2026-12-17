# Rank eleven: exact maximum 54

For binary matrices of rank eleven over F₂, with row and column weights at most three and no all-one 2 by 2 submatrix, the maximum number of ones is **54**. A rank-ten extremal Fano-plus-Petersen direct sum has 51 ones; adding a disjoint rank-one 3-star gives the lower witness.

## Dimensions

By the [charging bound](https://github.com/goldaj/p-vs-np/commit/44adb0bef18925c4a7b91af7bb4b18e8e021d0cf), a counterexample has E in {55,56,57,58}. A leaf pivot removes at most three ones and one rank, contradicting [the rank-ten maximum of 51](RANK_TEN_EXACT.md), so there are no leaves. Any two weight-two rows have disjoint column supports: otherwise deleting their three support columns drops rank by at least two and leaves at least 46 ones, exceeding [the rank-nine maximum of 45](RANK_NINE_DIMENSIONS.md).

For a shore of size a, its 3a−E weight-two rows have disjoint supports, hence are independent and can all be included in a basis. If 3a−E>11 this is immediately impossible. Otherwise the basis weight is B=33−(3a−E). On the opposite shore of size b, if there are p singleton column labels, then p≥2b−B. For a≥21 and E=55,56,58 this exceeds 11, using b≥ceil(E/3); for E=57 equality can occur only at a=21,b=19,p=11. Then all other eight labels are weight-two and private–private, impossible because all columns have full weight three. In general a private–private pair cannot be a full weight-three column: its third row would hit both that column and a singleton of one endpoint, causing a forbidden rectangle. Thus both shores have size 19 or 20.

E58 is excluded by [pair deletion](RANK_ELEVEN_UPPER_57.md), and E57 by [dimension reduction](RANK_ELEVEN_57_DIMENSIONS.md) and [the cubic finite case](RANK_ELEVEN_UPPER_56.md). For E55 or E56 with a=20 and b=20, the basis requirement p≥2b−B forces p≥12 except E56's equality candidate p=11; its nine private–private pairs exceed the four degree-two columns. For a=20,b=19, E55 gives p≥10 and 29−2p pair labels (at most two private–private), implying 29−2p−2≤3(11−p), contradiction. E56 analogously gives p≥9 and 28−2p pair labels (at most one private–private), again a contradiction. Only 19 by 19 remains.

## Near-cubic enumeration

Let d=57−E, one or two. Both shores have exactly d weight-two labels. Include those rows in the basis; its weight is 33−d. For p private/singleton labels there are 24+d−2p pairs and p−5−d triples. The pair restriction gives 24+d−2p−d≤3(11−p), so 5+d≤p≤9.

The [enumerator](rank11_near_cubic54.mjs) canonicalizes the triple memberships by private/nonprivate class, marks d deficient basis rows, and marks zero to d exceptional private–private pairs. It completes all bare nonprivate edges and private attachments subject to basis degrees, the no-rectangle overlap, and disjoint supports of deficient rows. The marks forbid any added incidence in an exceptional pair column. Since every deficient row is already in the basis, all eight additional rows must have weight three. For every full-rank basis support, calculate all 2,047 nonzero row combinations and count all individually allowed extra triples. The count is optimistic because it does not enforce mutual compatibility or every full-column weight in the extension; this only strengthens exclusion when it is below eight.

| E | p | Completed supports | Max legal extra triples |
|---:|---:|---:|---:|
| 56 | 6 | 26,242 | 5 |
| 56 | 7 | 9,737 | 6 |
| 56 | 8 | 3,112 | 6 |
| 56 | 9 | 437 | 4 |
| 55 | 7 | 11,959 | 6 |
| 55 | 8 | 4,881 | 5 |
| 55 | 9 | 1,410 | 7 |

The 57,778 near-cubic supports and the preceding 46,181 cubic supports were processed to completion. The Node scripts check exact bits and counts; none depends on numerical optimization. This is a fixed-matrix analytic/finite computation, not a Lean theorem, general circuit lower bound or OpenGoat submission.
