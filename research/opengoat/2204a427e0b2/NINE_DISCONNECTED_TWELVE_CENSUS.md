# Nine masks versus a disconnected twelve-mask shore

For fixed local supports in the same normalized zero-cross-shore pairing model as [the paired-nine census](NINE_MASK_PAIRED_CENSUS.md), there is no odd-characteristic rank drop when one shore has nine supported masks and the twelve-mask shore has a disconnected active edge graph. The **connected twelve-mask case remains open here**; the general minimum is not tightened. This is a finite exact computation, not a Lean certificate or platform submission.

Each principal Pfaffian is a product over components. Each nontrivial component contributes at least two masks including the empty mask. Thus a disconnected twelve-mask shore factors only as 2×6, 3×4 or 2×2×3. Components with support 2 are edges; support 3 requires a two-edge path; support 4 is a three-edge star or a triangle. For support 6 there are at most five edges and six active vertices. A connected graph with at most three edges cannot give six masks; with four edges it is a five-vertex tree or a connected graph on four vertices. A nonstar five-vertex tree forces at least two four-masks, and the star forces none. On four vertices the four-edge choices are a cycle and a triangle with a leaf, both retained with the full four-mask present. With five edges all higher masks must vanish; the rank-two edge graph is complete multipartite, yielding only the five-leaf star or the complete four-vertex graph minus one edge. The generator enumerates all permutations and distinct products of these possibilities, whether or not every coefficient choice is realizable.

True stars on the nine-mask shore are already covered by the arbitrary-width star result used in the [paired-nine census](NINE_MASK_PAIRED_CENSUS.md). For the nonstar shapes, use its 55 anchored six-wire representatives. The computation retains all interleavings with the first wire on the anchored left shore, including reflection duplicates, and takes an exact maximal minor of each 8×11 binary phase block.

| Right width | Support bank | Interleavings | Cases |
|---|---:|---:|---:|
| 6 | 375 | 462 | 9,528,750 |
| 7 | 735 | 792 | 32,016,600 |
| 8 | 168 | 1,287 | 11,891,880 |

Across **53,437,230 checks** all selected maximal minors were signed powers of two. There was no odd-prime fallback or rank drop. The ordinary flattening has the same rank over the rationals and all odd-characteristic fields with the same masks and nonzero support weights.

```sh
node nine_disconnected_twelve_banks.js
g++ -std=c++17 -O3 nine_disconnected_twelve_scan.cpp -o scan
for w in 6 7 8; do ./scan 6 "$w" L6.txt "R$w.txt"; done
```
