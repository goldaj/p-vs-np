# The exact cyclic width-four pin at length 22

The minimum under full-cycle invariance is **55 clauses**. A signed width-four cube forces at least one 1 (zero must be excluded), and each orbit has length 11 or 22. One full orbit is forced by a weight-one input and one all-ones orbit by the all-ones input. With total cost at most 44, the remaining budget after that full orbit permits either one more full orbit or a subset of short orbits, with the all-ones requirement retained.

[node replay_cyclic_22.mjs](replay_cyclic_22.mjs) tests all **525,350** eligible combinations at budget 44, on the **190,745** nonzero binary necklaces and **4,995** signed orbits. There is no cover. At cost 55 the code finds (support mask, required-ones mask, orbit cost): (1031,2,22), (3585,3072,22), (6147,6147,11). The separate full truth-table check covers all nonzero assignments and leaves only zero. The same witness lifts to 5n/2 clauses when 22 divides n by using disjoint residue classes.

The exact lower bound here uses cyclic invariance. It is not a bound for unrestricted pinning, a Lean theorem, or a complexity-class result.