# The exact size gap for an odd-only 2-CNF gate

[OpenGoat survey](https://opengoat.com/c/pnp/t/de1db1cd51d7). Self-contained proof and finite endpoint check. This is a survey, not a Lean submission.

The gap is exact. Collapse the implication digraph into SCCs and pair each C with its literal complement. Models are successor-closed sets of true SCCs, choosing exactly one per pair. For models A,B with A≠B, take a sink C in the DAG induced by B\A. Change C̄ to C. Every successor of C is true in B, and by the sink choice was already true in A. Conversely if an unchanged true X implied the removed C̄, then C implies X̄ by contraposition, and X̄ is in B\A (X cannot be true in B); this contradicts the sink choice. The flip is valid; iterate to B. Thus each flexible pair flips alone between models somewhere, so its original variable block has even size because all models are odd. Forced pairs contribute no freedom.

There are at most r flexible pairs. With at most r−1 there are ≤2^(r−1) models. With r flexible pairs, substitute their orientation bits and all forced values back into the original 2-CNF. The new formula remains width ≤2. If not identically true, a nontrivial clause excludes at least one quarter of the r-cube. Hence a submaximal gate has ≤3·2^(r−2) models.

Sharp: put one disequal pair and r−1 equal pairs on disjoint coordinates, plus a fixed zero if n is odd. Every orientation gives an odd model. The extra clause x₁∨x₃ removes exactly a quarter. For OR coverage of all odd words by B+t gates, B=2^(n−1−r) and M=2^r, every submaximal gate loses ≥M/4 from its cardinality budget. Thus B·M≤(B+t)M−sM/4 and s≤4t, even with overlaps.

## Details

A satisfiable 2-CNF never has a literal and its complement in one SCC. A pair corresponds to a block of original variables, each with one sign in each SCC. Unit clauses are handled by the implication from the complement to the literal. Unsatisfiable gates have zero models and already satisfy the submaximal upper bound. In the flip argument we work with the distinct-component edges of the condensation DAG, not SCC self-loops.

The SCC orientation coordinates of any model determine every original value. In the full-cardinality equality case the r flexible blocks each have size exactly two, with no remaining coordinate for n=2r and exactly one forced coordinate for n=2r+1. A phase (equal or disequal) is required on each signed pair; the combined fixed parity must be odd. This characterizes individual maximum slices, not the number of distinct clauses in an entire cover.

An exhaustive truth-table check of the displayed endpoint construction for n=4 through 17 gives [n,max,submax] rows `[[4,4,3],[5,4,3],[6,8,6],[7,8,6],[8,16,12],[9,16,12],[10,32,24],[11,32,24],[12,64,48],[13,64,48],[14,128,96],[15,128,96],[16,256,192],[17,256,192]]`. The example and gap proof hold for all r≥2, not just those checks.
