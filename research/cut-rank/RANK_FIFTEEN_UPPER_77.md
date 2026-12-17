# Rank fifteen: 75 to 77 ones

The rank-fourteen witness with 72 ones plus a disjoint 3-star gives 75. Charging gives an upper bound of 79. In an E≥76 candidate there are no leaves (the rank-fourteen maximum is 72), and any two weight-two row supports are disjoint (otherwise deleting their at most three columns leaves ≥67 at rank ≤13, exceeding 66). Thus all deficient rows on a shore of size a are independent and can be selected in a basis. For a shore of size b opposite it, B=45−(3a−E) is the basis weight, p≥2b−B singleton labels, pair labels number 3b−B−2p, and at most 3b−E exceptional private–private pairs can be full-matrix weight two. The other pairs need capacity at most 3(15−p), implying p≤45+B−E and hence 6a+2b≤135+E. If E=79 both shores have ≥27 vertices, contradiction. For E76–78 both have ≥26 and neither can have ≥27. Only 26 by 26 remains.

## Excluding 78

The matrix is cubic, its row basis has 45 incidences, and the 26 labels have p singletons, 33−2p pairs and p−7 triples. There are q=15−p nonprivate vertices. Every pair (high column) meets a nonprivate vertex. Thus 7≤p≤12. The disconnected maximum at rank 15 is 75 by rank additivity and the established smaller bounds, so this case is connected.

At p=12 there are nine pairs and three nonprivate rows each with three private high neighbors (saturated). By the [charging proof](https://github.com/goldaj/p-vs-np/commit/44adb0bef18925c4a7b91af7bb4b18e8e021d0cf), a private vertex with two highs and a full singleton cannot join two saturated vertices. Thus all saturated vertices have only one-high neighbors, which forces an isolated Fano block by [the isolation argument](RANK_NINE_DIMENSIONS.md), a contradiction.

At p=11 there are 11 pairs and four nonprivate vertices. At most one pair has both endpoints nonprivate, since 12 row slots are available. If there is none, three are saturated and the remaining row has two private highs, insufficient to provide distinct good neighbors to all saturated rows (otherwise one isolates a Fano block). If there is one q–q high, its two endpoints each have two private highs and the other two nonprivate rows are saturated. The third row hitting the q–q high chooses one endpoint U and both its private neighbors to cancel their highs, consuming all three entries. Neither of these private neighbors can have another high: attaching to the unchosen endpoint would create another hit; attaching to a saturated row would require all three private neighbors of that saturated row to be chosen. A good neighbor of a saturated row must therefore meet the other endpoint V. In the third row of that high at V, choosing V forces its other private neighbor's singleton and forces U to cancel the q–q high; the two private neighbors of U then each contribute at least one entry (singleton or surviving high), giving four incidences counting the designated high. This is impossible.

For p=7..10 the [compiled replay](rank15_cubic78.cpp) enumerates triple label membership types and bare q–q edges up to permutations preserving triple memberships, then completes all private attachments. It rejects duplicate overlaps and a good private vertex linking two saturated rows. To count extra rows it enumerates all nonprivate coefficient subsets and at most three private vertices. A selected private vertex must have all its high nonprivate neighbors also selected, or its high survives alongside its singleton, creating a rectangle. All individually legal extra triples are counted; at least eleven are required.

| p | Full-rank supports | Maximum legal extra triples |
|---:|---:|---:|
| 7 | 9,317 | 5 |
| 8 | 33,127 | 7 |
| 9 | 44,977 | 9 |
| 10 | 24,387 | 8 |

Run `g++ -O3 -std=c++17 rank15_cubic78.cpp -o check; for p in 7 8 9 10; do ./check "$p"; done`. Both 76 and 77 remain open. No result here is a general circuit claim, Lean theorem or OpenGoat submission.
