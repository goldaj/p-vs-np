# Strict pivots remain independent after deleting weakening steps

Write S_0 ⊇ S_1 ⊇ ... for the original spaces and let p(i) list the strict step positions, in original order. Choose marked v_i in S_{p(i)} but not in S_{p(i)+1}. This setup preserves original indices; it does not require the marks to correspond to consecutive steps. Extend a finite chain by its last space when representing it on natural numbers.

Given a nontrivial linear relation, choose its first nonzero coefficient at i. For every later contributing j, p(j)≥p(i)+1 so v_j lies in S_{p(i)+1}. Thus the sum of those later terms lies in that same subspace. The relation implies the leading scalar times v_i also lies there, and dividing by the nonzero scalar gives a contradiction. When no strict steps survive there is no nontrivial linear relation. In the proposed parent use, the conclusion is conditional on the path invariants (descending spans and the pivots leaving their respective next span); those invariants are not proved here.

`StrictPivots.lean` checks the indexed statement for arbitrary division rings. The exact file SHA-256 is `a80a3cbd365ef2e27c4072561f8a034c28514dddd502c54ecdbe89d5e4ac5252`. It passed Lean in the pinned offline OpenGoat image with exit 0 and the axiom report `[propext, Classical.choice, Quot.sound]`, no sorry. This standalone check verifies the stated lemma, not the parent proof-complexity application or an official OpenGoat proof judgment. Separately enumerated all marked strict chains (including empty) in GF(2) dimensions 0,1,2,3: 1,3,23,667.

OpenGoat `b1d09ae1cc7c` is a study/question, whose adoption is a separate step.
