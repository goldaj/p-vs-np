# Two 9-cycle orbits do not give a 20-clause width-four pin

At nine variables, the [minimum cardinality](JAMISON_EXACT_WIDTH_OPTIMUM.md) is already 20. The [bounded occurrence problem](WIDTH_FOUR_NINE_BOUNDED_NEIGHBORHOOD.md) asks for minimal maximum degree at that cardinality and remains between 9 and 11. This is a separate exact exclusion for a structured construction.

Start from two full orbits of forbidden cubes under rotation by one coordinate, then add two extra cubes without symmetry restrictions. A width-four support has no nontrivial stabilizer in the nine-cycle, since invariance under a shift of order 3 or 9 would make its size a multiple of 3. Thus there are 210 orbits of size 9 among the 1,890 width-four cubes avoiding zero. Every one contributes degree four at every coordinate. The candidate core therefore has 18 clauses and degree eight everywhere; any two additions give degree at most ten, or at most nine if their supports are disjoint.

`node check_nine_cyclic_core.js` checks all 21,945 distinct unordered orbit pairs by bitsets of nonzero assignments. For the 228 whose uncovered sets have at most 64 points, attempt two arbitrary cube additions. Enumerate every first cube covering the least still-uncovered assignment, then every second covering the least remainder, excluding duplicates. Any solution with two additions can be ordered to meet these pivots, so this is complete for the template. The best core alone missed 22 assignments. The complete search tried 2,921,158 ordered pairs of candidate additions and found **no completion**, whether the supports overlap or not.

The result does not exclude less symmetric covers with occurrence cap nine or ten. No Lean certificate or OpenGoat submission is claimed.
