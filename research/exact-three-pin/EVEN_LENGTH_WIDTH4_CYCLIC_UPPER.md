# A uniform cyclic width-four pin for all even n≥10

There is a cyclic pin of width four and at most **5n/2 clauses for every even n≥10**. This is a constructive upper bound, not an unrestricted or universal cyclic lower bound.

## Odd half-length construction

For n=2m with odd m≥5, use the union of the rotations of the following cubes. Each listed support has four distinct positions; positions on the support not designated as ones are zero.

| Cube | Support | Required ones |
|---|---|---|
| A | {0,1,2,m−1} | {1} |
| B | {0,1,m,m+1} | all support |
| C | {0,m−2,m−1,m} | {m−1,m} |

A has 2m rotations since it has a unique one. C also has 2m: its required ones form an adjacent pair whose set is not invariant under any nontrivial translation for n≥10. B has m distinct rotations, since its two adjacent pairs are antipodal and no smaller translation fixes their set. Thus the union has at most 5m cubes. Every cube has a required one, so zero is uncovered.

Pair positions i and i+m into symbols in {0,1,2,3}. Along the paired word the shift by m swaps the two bits of each symbol. A word avoiding all three cube orbits yields an allowed length-m walk from state (x₀,x₁,x₂) to its componentwise swap, with state transitions (a,b,c)→(b,c,d). The transition forbids A when b,c,d on one strand are 0,1,0 and a on the opposite strand is 0; forbids C when d on one strand is 0 and b,c,d on the opposite strand are 0,1,1; and forbids B when c=d=3. These conditions are invariant under swapping the strands. Conversely, every nonzero word gives some nonzero start state by rotating the word.

A twisted walk can return by swapping its edges, so its endpoints lie in the same strongly connected component. [The finite certificate](twisted_pair_automaton.mjs) enumerates all 64 states and all possible transitions: the only cyclic components containing a state and its swap are the zero loop, the directed 4-cycle 4→18→8→33→4, and the 2-cycle 12↔51 (encoding 16a+4b+c). The swapped return would give total length 2m in the 4-cycle, impossible for odd m. In the 2-cycle, swap fixes both states, so any return has even length, also impossible. The zero loop has no nonzero strand. Thus no nonzero word avoids the cubes. `node twisted_pair_automaton.mjs` verifies every finite graph assertion used here.

## Lift to every even n≥10

If q divides n, put independent copies of a cyclic q-pin on each residue class modulo n/q. A unit translation permutes the copies and rotates them when wrapping within a residue class. Distinct clauses therefore retain width four and cyclic invariance, and the count scales by n/q. If the odd part of n is at least 5, use the above construction at twice that odd part. If the odd part is 3, n is divisible by 12, and the [length-12 witness](WIDTH4_COMPOSITE_CYCLIC_MINIMA.md) has 30 clauses. Otherwise n is divisible by 16, and the [length-16 witness](CYCLIC_PINS_FOUR_MORE_SIZES.md) has 40 clauses.

This extends the explicit pin upper bound; it neither asserts a complexity separation nor a Lean theorem.