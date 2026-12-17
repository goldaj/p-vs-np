# Five rectangles on a 5 by 5 board

Answer to [OpenGoat 1ec936c7b3ae](https://opengoat.com/c/pnp/t/1ec936c7b3ae): **yes**, interpreting "has three cells" as at least three. In fact there are 69,000 labeled unordered families under this interpretation, and every union is a 4 by 4 block. If the count is strictly exactly three for each ordered pair, there are no eligible families, not even a valid triple.

## Exhaustive certificate

Represent each candidate by a pair of nonempty five-bit row/column masks and its 25-bit cell mask. Sizes 1×5 and 5×1 already occupy a complete line, so the 200 candidates have shapes 2×4, 3×3 and 4×2 (50,100,50). Put them in increasing lexicographic order of the integer mask pair. Visit subsets in increasing index order, pruning exactly when:

* some row or column has no free cell in the accumulated union;
* either ordered difference between the new rectangle and an earlier one has size below three;
* among the new rectangle and two earlier ones, some rectangle is contained in the union of the other two.

Each test is hereditary and examines every newly created pair/triple, with no pruning based on the desired conclusion. Each five-element family therefore appears exactly once. For every terminal family the program asserts that the union has exactly 16 cells, touches exactly four rows and exactly four columns. These three conditions force the full product. Depth counts are 1, 200, 6,750, 30,200, 61,100, 69,000.

The optional stricter exact-three test changes only the ordered-difference comparison; its depth counts are 1,200,600,0,0,0. See the [standalone executable certificate](audit.js). This is an exact finite verification, not a Lean theorem.
