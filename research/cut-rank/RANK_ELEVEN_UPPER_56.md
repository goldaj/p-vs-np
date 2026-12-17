# Rank eleven: upper bound 56

The [dimension reduction](RANK_ELEVEN_57_DIMENSIONS.md) leaves only cubic 19 by 19 matrices at 57 ones. The following complete finite enumeration excludes those. Together with the known lower witness of 54, **54 ≤ Emax(11) ≤ 56**. This does not resolve 55 or 56.

Pick a row basis of 11 rows. Its 19 nonzero column labels have weights 1, 2 or 3. If there are p singletons, the numbers of pairs and triples are 24−2p and p−5 (19 labels and 33 basis incidences). The singleton labels are distinct, since equal labels determine equal full columns and cubic columns would then give a C4. A weight-two label cannot join two private-bearing basis rows: the one remaining full-column incidence corresponds to a nonbasis row whose coefficient set selects exactly one of the endpoints, hence also that endpoint's singleton, creating a C4. Thus every pair uses at least one of the q=11−p nonprivate vertices. Values p≤4 are impossible because the triple count would be negative. Values p≥10 are impossible because 24−2p>3q. The allowed range is p=5 through 9.

Enumerate the triple labels, requiring pairwise intersections at most one (otherwise the basis already has a C4). Canonicalize by the counts of each heavy-label membership pattern in the private and nonprivate vertex classes, allowing all permutations of the triple labels. If hq counts their nonprivate incidences and a=24−2p, the number of entirely nonprivate pair labels is z=3q−a−hq; enumerate all z such bare pairs. Then assign every private vertex the remaining one or two nonprivate neighbors, in sorted order for equal triple-membership type. A zero remaining degree is allowed. At each step enforce the basis degree budget and reject any pair already contained in a triple. This is a covering enumeration: labeling the nonprivate vertices arbitrarily permits duplicates up to overall symmetry, but loses no profile. All completed supports are checked for rank 11.

Each additional row is a nonempty basis XOR. For each of the 2,047 coefficient subsets check degree three and overlap at most one with each basis row, excluding the basis rows themselves. The maximum below counts every individually legal nonbasis row before mutual overlap and column capacity constraints. In a cubic 19-row matrix at least eight such possibilities are necessary.

| p | Triple profiles | Completed supports | Maximum possible extra row types before pairwise tests |
|---:|---:|---:|---:|
| 5 | 1 | 33,645 | 4 |
| 6 | 4 | 9,615 | 6 |
| 7 | 9 | 2,532 | 5 |
| 8 | 11 | 351 | 5 |
| 9 | 11 | 38 | 5 |

All 46,181 supports were processed to completion. The [exact Node.js script](rank11_cubic57.mjs) is dependency-free. This is a small fixed-matrix computational result, not a Lean theorem, general circuit bound or OpenGoat submission.
