# The sharp clause count at minimum 2-CNF cover size

[OpenGoat survey](https://opengoat.com/c/pnp/t/cc0523a681b0). A combinatorial count, not a Lean submission.

Yes, 4r+2 is sharp. By the SCC flip argument (survey de1db1cd51d7), every odd-only 2-CNF slice has at most 2^r models, and at equality its flexible blocks are r disjoint signed pairs and the remaining bit is fixed. Exactly 2^r gates covering all 2^(2r) odd words force every gate to have equality.

Each used signed pair requires its two defining binary clauses in that gate: after restricting the fixed bit, a clause touching two independent pairs is not valid on the full orientation cube, and all valid clauses involving the fixed bit become tautologies. The two forbidden orientations of a pair each need their own clause. Distinct signed pairs (support plus phase) require disjoint two-clause sets.

Let q be the count of used signed pairs. A uniform odd word satisfies each phase with probability 1/2, by uniformity of any proper coordinate projection. It must satisfy at least r of the q phases, since it is in some gate. Thus q≥2r. If q>2r the pair clauses already give 4r+2. If q=2r, every word satisfies exactly r phases, whose supports must be disjoint because they form its gate pairing. Two different supports sharing one endpoint could be satisfied simultaneously on three coordinates, which extend to an odd word for r≥2, a contradiction. So the distinct supports are disjoint, necessarily r pairs with both phases, leaving a common unused bit z. Both values of z must occur in the cover. For each value at least one valid non-tautological clause mentioning z is needed to force it; the z literal must have that value’s sign since all other bits vary. These contribute two distinct additional clauses.

Sharpness: fix r pair supports, take all 2^r phase choices, fix z to make the parity odd. Their union has four clauses per pair and the two units.

The individual equality classification is proved by complementary SCC flips in the [companion argument](https://github.com/goldaj/p-vs-np/commit/61d45a28e5143b03d922cef0d4ef1c5afabb798a). Restricting the fixed bit leaves each pair's two possible orientations independent of all others. For clauses not mentioning the bit, the only non-tautological ones valid on the orientation cube refer to the variables of one pair. This is why both forbidden patterns of each pair need their own original clauses. The proof does not assume the fixed coordinate is written as a unit or is common to all gates until the equality case of the counting argument proves a common coordinate.

Enumeration of the construction at r=2 through 7: `[{"r":2,"clauses":10,"oddWords":16},{"r":3,"clauses":14,"oddWords":64},{"r":4,"clauses":18,"oddWords":256},{"r":5,"clauses":22,"oddWords":1024},{"r":6,"clauses":26,"oddWords":4096},{"r":7,"clauses":30,"oddWords":16384}]`. The analytical lower bound is for all r≥2.
