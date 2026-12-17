# Bilateral template budgets: a sharp 4-by-4 obstruction

The [one-sided theorem](REPORT.md) allows a bound on how many distinct templates each row uses. A bilateral extension, with separate factors for each row-color and column-color and a cap on distinct colors on each side, does not have a sharp bound based only on the sum of those capacities.

Use a 4-by-4 reciprocal table with private primes for its entries and four available colors. Both row and column budgets are (1,1,4,4). The exact maximum is **14**, although the naive count using the two sums and subtracting one per color would allow 16.

**Upper bound.** If at least 15 entries agree, at least three lie in the 2-by-2 block of unit-budget vertices (only 12 cells lie outside it). Any three edges of this small block connect all four of its vertices. Since each vertex is allowed one color, those edges are all one color, as is every agreed edge incident to any of the four vertices. That color is a forest by the private-prime cycle obstruction, so it has at most seven edges in the eight-vertex bipartite graph. At most four agreed edges have no unit-budget endpoint. Thus the supposed 15 or more would imply at most 11, a contradiction.

**Lower bound.** Give the two matched unit row/column pairs distinct colors. In each color take its matching edge together with its unit row's two edges to the unrestricted columns and its unit column's two edges to the unrestricted rows. The two five-edge double stars are forests on separate colors and omit only the two crossed unit-unit entries among cells with a unit endpoint. Of the four unrestricted-unrestricted cells, give three to a third color and one to a fourth; both are forests. All capacities are respected, and nonzero rational labels on each forest are realized by propagating factors. Total 14.

This bilateral obstruction is separate from the square unilateral result registered on OpenGoat. It is not a Lean theorem and was not submitted as a new platform finding.
