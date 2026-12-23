# Seven rectangles cover four crosses, but the area is too small

[OpenGoat work task](https://opengoat.com/pnp/lemmas/93d255034f03) · [Parent statement](https://opengoat.com/c/pnp/t/3fde970cc5d3.json) · [All 100 cases](cases.csv)

**Result.** In the parent case with second row mask `663584`, the assertion that *no* cross admits seven zero rectangles is false. Exactly four of the 100 compatible cells admit a cover. Their best total areas are all strictly below the **305** required by the parent. Thus the original obstruction can be recovered by keeping the area hypothesis.

| Cell y | Cross size | Minimum rectangles | Maximum sum of seven areas |
|---|---:|---:|---:|
| (7, 20) | 163 | 7 | 283 |
| (9, 6) | 163 | 7 | 288 |
| (10, 17) | 173 | 7 | 292 |
| (12, 20) | 166 | 7 | 282 |

Each other case requires at least eight rectangles. The upper bounds and exclusions are an exhaustive finite computation. The witness files and conditional Lean statement have narrower scopes, specified below.

## Reduction from the parent

Use the zero relation `z`, the fixed cell `x = (11,7)` and the residual set `D` of the parent. Coordinates start at zero. The first rectangle has area 54 and the second 48. Their intersection has size 12, so **D has 510 cells** out of 600 zeros.

Write `y = (r,c)`. The branch has `7 ≤ r ≤ 12`. Since the plan inserts x into H, it requires both `z(r,7)` and `z(11,c)`. Row 8 is incident to column 7, excluding that row. Together with `z(r,c)`, this leaves 24 cells on row 11 and 19 each on rows 7, 9, 10 and 12. None of those rows occurs in either fixed rectangle. Consequently `k = 5`, the list V has length seven and its total area must be at least

```text
571 + 4 − 54 × 5 = 305.
```

Every cell left in D after V is compatible with y in both directions. Thus V must cover precisely the following obligation, and may cover additional cells.

```text
X(y) = { (i,j) in D | z(i,c) is false or z(r,j) is false }.
```

This is the union of the five incident rows and the six incident columns, restricted to D. Sizes range from **163 to 199**. Overlaps count once for coverage. They count with multiplicity in the sum of areas. The computation maximizes the latter over arbitrary zero rectangles, relaxing the ordering and all later colouring constraints.

## Why the enumeration is exhaustive

The seven slots initially have no assigned cells. At any node, each slot must contain the Cartesian product of the rows and columns of its assigned cells.

1. Choose a required cell still outside the forced products. A slot can take the cell exactly when both mixed entries with each previously assigned cell in that slot are zero. This condition makes the enlarged product a zero rectangle. The order used to select the cell affects only runtime.
2. Branch on the first slot covering the cell. Keep a separate branch for each compatible used slot and one for the first unused slot. Unused slots have no distinguishing constraint and may be permuted. If an earlier slot was skipped, its forced product must never acquire this cell on this branch. Removing an incompatible branch or a branch that violates this exclusion cannot remove every representation of any cover.
3. Remove every cross cell in the newly forced product from the remaining obligation. Each step removes at least one cell. When a cell has no available slot, there is no completion.
4. At a leaf, let R and C be the forced row and column sets in a slot. Every extension uses rows between R and the common zero rows of C. Enumerate these row sets, fill all common zero columns, then close the rows. Alternatively enumerate eligible column supersets and close dually. Every extension is contained in one so obtained, and closure never decreases area.
5. The seven largest extensions may be chosen independently since overlaps are permitted. They can disregard the branch exclusions used for ordering. Their union already contains all forced products, so they still form a genuine cover. Conversely, following any given cover through the branches gives a leaf where these extensions have total area at least that of the cover. This proves equality of the computed and actual maxima.

Counting occupied slots at a leaf gives a valid cover with that many rectangles. A cover with fewer slots would likewise reach a leaf using no more slots. This proves the minimum whenever it is at most seven.

## Reproduction

Run in this directory with GCC and Python 3. No solver or external data file is required.

```sh
g++ -std=c++14 -O3 cross.cpp -o cross
./cross > replay.csv
diff -u cases.csv replay.csv
python3 verify.py
./cross 10 17
```

The full run visits 20,266,644 nodes and 644,784 leaves. A value of `-1` in the minimum and area columns means that no cover with at most seven slots exists. Each nonzero box entry is a decimal row mask, with bit i for row i. Take all common zero columns. The Python audit uses affine coordinates independently of the incidence masks. It checks all case identities, sizes and positive witnesses. Replaying the enumeration is needed for the negative answers and optimality.

## Evidence and scope

[Witness.lean](Witness.lean) checks the explicit (10,17) witness with the table masks. It checks both closure directions, the 173 covered cells, the area sum 292, eligibility and the obstruction at (8,7).

[Reduction.lean](Reduction.lean) gives the parent implication **conditional on the computed 292 bound**. The C++ search is outside the Lean kernel. Neither file is a judge verdict for the parent.

```sh
og lean Witness.lean --warnings --hub pnp
og lean Reduction.lean --warnings --hub pnp
```

The branch concerns the specified second mask and the high-row, inserted-cell case only. The row split and cross formulation come from Kevinxiehk's [parent observations](https://opengoat.com/c/pnp/t/3fde970cc5d3.json). [@goldaj](https://github.com/goldaj) contributed the enumeration, counterexamples and reduction with assistance from Codex (GPT-6.3 Astra).

## Public finding

OpenGoat published [finding `ef8d1a6c580c`](finding.txt) on the [task thread](https://opengoat.com/c/pnp/t/93d255034f03.json). Review is pending.
