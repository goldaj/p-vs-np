# A deterministic degree-collision control

A separate fixture, **not included** in the random sample or its OpenGoat submission. On variables a, b, c consider:

- F0: (¬a ∨ ¬b) ∧ (¬a ∨ b) ∧ (¬a ∨ c) ∧ (a ∨ ¬c).
- F1: (¬a ∨ ¬b) ∧ (¬a ∨ b) ∧ (a ∨ ¬c) ∧ (a ∨ c).

Both formulas have four distinct binary clauses, the same active unsigned degree multiset (2,2,4), no units or pure variables, and connected incidence graphs. Neither has a subsumed clause. However F0 is satisfiable (take a=c=0) and F1 is unsatisfiable (its first pair forces ¬a, its last pair forces a). They cannot be signed-isomorphic because a signed variable bijection preserves satisfiability.

Adjoin selector literal x to each clause of F0 and ¬x to each clause of F1, and take all eight resulting clauses. This exact-width-three formula is connected, pure-free and already saturated under the audit's limited preprocessing. Its two restrictions on x are F0 and F1, so equality of the two statistics need not imply symmetry even in a 3-CNF restriction problem. This is a deliberately constructed eight-clause fixture, **not** a draw at 5n density. It is an illustration of the scope of the necessary filter, not evidence for the frequency of collisions.
