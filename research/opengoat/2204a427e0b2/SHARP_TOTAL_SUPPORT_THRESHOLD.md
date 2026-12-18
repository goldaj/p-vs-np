# Sharp total support threshold: 22 masks

**In the fixed-support normalized Pfaffian model with zero cross-shore skew, the minimum total support for odd-characteristic dependence of ordinary cut rank is 22 masks (counting the empty mask on each shore).**

The [eight-mask theorem](EIGHT_MASK_SHORE_GENERAL.md) requires at least nine supported masks on both shores. The cases [9+9 and 9+10](NINE_MASK_PAIRED_CENSUS.md), [9+11](NINE_ELEVEN_CENSUS.md), [10+10](TEN_MASK_PAIRED_CENSUS.md), [10+11](TEN_ELEVEN_CENSUS.md), and 9+12 now exhaust all remaining totals at most 21, up to exchanging shores. The [actual 11+11 chart](FIELD_DEPENDENT_CUT_RANK.md) supplies equality: its sign determinant is 196608, with rank 10 over F3 and 11 over F5, independently recomputed from its phase table. This is a minimum **total**, not a minimum of eleven on each shore or a general wire-count bound.

## Closing the 9+12 case

The [disconnected twelve-mask census](NINE_DISCONNECTED_TWELVE_CENSUS.md) certifies 53,437,230 checks. For the connected nonstar case, remove isolated vertices and let m be the number of supported two-masks (edges). Full stars are settled independently by the previous star argument.

- With eleven edges, all higher masks vanish. The edge graph is complete multipartite by the rank-two characterization. The nonstar possibilities at eleven edges are K1,2,3 and K1,1,5. Both are included.
- With ten edges, exactly one higher mask can be nonzero. It has size four, since vanishing of every principal four-Pfaffian would force skew rank at most two. The nonsingular four-block argument in the [9+11 case](NINE_ELEVEN_CENSUS.md) implies no active wires outside that block, since otherwise there is a second nonzero four-mask. Four wires cannot carry twelve masks.
- For m≤9, the generator enumerates connected graphs on five through eight vertices. A graph with at least nine vertices in this range is a tree or a nine-edge unicyclic graph. In a tree with maximum degree d≥3, each off-star edge pairs with at least d−1 spokes, yielding distinct forced four-masks; the weaker bound (m−d)(d−2) already exceeds the budget for m=8 or 9 unless a star. A path has more than enough disjoint pairs. In a nine-edge unicyclic graph with d≥3 the same weaker bound gives at least six pairs (3≤d≤8); multiple perfect matchings of a four-set can only come from the unique cycle if it is a four-cycle. Discard its two pairs and at least four forced masks remain, exceeding the budget of two. A nine-cycle has more disjoint pairs and none to discard.
- For each remaining graph, count perfect matchings on every even subset by pairing the lowest vertex with each possible neighbor and recursing. Zero matchings force absence, one forces presence, and two or more are optional. Keep all support sets of cardinality twelve allowed by these tests. This is an overapproximation, so it does not depend on sampling coefficients.

| Connected right width | Support bank | Interleavings | Exact rank certificates |
|---|---:|---:|---:|
| 5 | 645 | 126 | 4,469,850 |
| 6 | 2,955 | 236 | 38,355,900 |
| 7 | 126 | 396 | 2,744,280 |
| 8 | 0 | – | 0 |

All **45,570,030** selected maximal minors were signed powers of two. This implementation keeps repeated projected columns and does not consolidate interleavings beyond anchored rotation and reflection, providing a check independent of deduplicated phase-column enumeration. The combined connected and disconnected runs cover **99,007,260** label/order comparisons under their documented conventions. The empty pair pivots by one; the remaining binary block differs from the original Schur complement by a factor of −2. A nonzero power of two maximal minor therefore certifies the same rank over every odd field. Rational-rank upper bounds remain upper bounds modulo any prime because larger minors vanish as integers.

## Reproduce

```sh
node nine_disconnected_twelve_banks.js
g++ -std=c++17 -O3 nine_connected_twelve_banks.cpp -o banks
g++ -std=c++17 -O3 nine_connected_twelve_scan.cpp -o scan
./banks
for w in 5 6 7; do ./scan 6 "$w" L6.txt "C$w.txt"; done
node rank_characteristic.js
```

The [disconnected report](NINE_DISCONNECTED_TWELVE_CENSUS.md) gives its separate run command. No Lean certificate or OpenGoat submission is claimed. This result is not a resolution of P vs NP and does not apply when the cross block is nonzero or when the supports change between fields.
