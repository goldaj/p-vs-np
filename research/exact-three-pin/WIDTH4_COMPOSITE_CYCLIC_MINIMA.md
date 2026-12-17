# Exact cyclic width-four minima for n=8,10,12

For exact-width-four unique-pin CNFs invariant under one full coordinate rotation cycle, the exact minima are **22, 25 and 30 clauses** at n=8,10,12. This is not a classification of all transitive permutation groups at these composite degrees.

A cube specifies four coordinates. The order of its cyclic stabilizer divides four, so every orbit length is a multiple of n/gcd(n,4). The unrestricted [Jamison lower bound](JAMISON_EXACT_WIDTH_OPTIMUM.md) is n+11. At n=10 rounding to a multiple of five already yields 25. At n=8,12 one must additionally exclude 20 and 27 respectively (which also excludes all smaller budgets including the candidate 24 at n=12, or ordinary integer thresholds below the tested budget).

The [bitset solver](verify_composite_cyclic.mjs) enumerates every valid signed cube orbit and uses one representative of each nonzero assignment orbit. Branch on an uncovered representative with the fewest affordable covering orbits. Memoization by uncovered set and largest remaining failed budget is valid because a previously chosen orbit covers no currently uncovered word. The search has no visit cap and completes at both tested budgets. A successful construction is verified separately on every word.

| n | Clause minimum | Seed masks [ones, zeros] |
|---:|---:|---|
| 8 | 22 | [51,0], [85,0], [1,14], [9,20] |
| 10 | 25 | [99,0], [1,522], [3,72] |
| 12 | 30 | [325,0], [1,22], [17,72] |

This is a finite symmetry-constrained result, separate from the [uniform even-size construction](WIDTH4_EVEN_CYCLIC_CONSTRUCTION.md). No Lean or OpenGoat submission is claimed.
