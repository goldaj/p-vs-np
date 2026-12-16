# Exact-three padding: a finite pin block

`ExactThreePin.lean` proves that an eight-clause block on four distinct Boolean variables has the unique satisfying assignment `0000`. A clause is represented by the two forbidden cube vertices along the direction of its omitted variable. The omitted-coordinate multiplicities are `[3,1,2,2]`, so the four variables occur `[5,7,6,6]` times. The last two can each provide one extra pad literal while respecting a fresh-variable occurrence bound of seven.

The file compiled offline in OpenGoat's pinned Lean image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. This checks the pin-block truth table, not a fully formalized reduction or an OpenGoat desk submission. The occurrence argument is separate. This does not improve the decision-complexity occurrence bound in [Tovey's 1984 paper](https://doi.org/10.1016/0166-218X(84)90081-7).

## Improved five-variable block

[`PinsAtMostSix.lean`](PinsAtMostSix.lean) checks a nine-clause block on five variables. Masks give the three distinct coordinates of each clause and the rejected assignment on those coordinates. Lean verifies a unique all-zero model and the exact occurrence profile `[5,5,6,6,5]`. Each degree-five variable may provide one additional positive padding literal, allowing up to three literals of padding in a fresh private block while keeping fresh variable occurrences at most six. For an original clause, a satisfying assignment therefore has a unique extension to this block; the unsatisfied assignments have no extension.

This file also compiled offline in OpenGoat's pinned Lean image (`sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`). The block is formally checked, not the general compiler or the complexity reduction. There was no OpenGoat desk submission or verdict for this standalone work.


## Degree-five variant

The new [Lean certificate](PinsAtMostFive.lean) checks an eleven-clause, seven-variable exact-width block with unique all-zero model and occurrence profile `[3,5,5,5,5,5,5]`. The first variable may pad two distinct clauses with no duplicate variable in a clause; using a fresh block per padding slot makes a direct parsimonious compiler. Keep declared variables after deleting tautologies and repeated literals. In a width-at-most-three input with m clauses, there are at most 3m padding slots, so the construction uses at most n+21m variables and 34m clauses. The extension is unique for each satisfying input assignment. This compiler argument is mathematical; Lean checks the finite block only. The table was found by a parallel search and checked independently over 128 assignments.

Compiled with `og lean PinsAtMostFive.lean --hub pnp --warnings` against official offline judge image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` on 16 December 2026. SHA-256 of the checked source: `0a941b208007dd1323a87ac840898fba55ba5f08d3313a3c13752ec2f4a60801`. No OpenGoat desk submission or verdict.
