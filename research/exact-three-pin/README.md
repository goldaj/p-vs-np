# Exact-three padding: a finite pin block

`ExactThreePin.lean` proves that an eight-clause block on four distinct Boolean variables has the unique satisfying assignment `0000`. A clause is represented by the two forbidden cube vertices along the direction of its omitted variable. The omitted-coordinate multiplicities are `[3,1,2,2]`, so the four variables occur `[5,7,6,6]` times. The last two can each provide one extra pad literal while respecting a fresh-variable occurrence bound of seven.

The file compiled offline in OpenGoat's pinned Lean image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. This checks the pin-block truth table, not a fully formalized reduction or an OpenGoat desk submission. The occurrence argument is separate. This does not improve the decision-complexity occurrence bound in [Tovey's 1984 paper](https://doi.org/10.1016/0166-218X(84)90081-7).

## Improved five-variable block

[`PinsAtMostSix.lean`](PinsAtMostSix.lean) checks a nine-clause block on five variables. Masks give the three distinct coordinates of each clause and the rejected assignment on those coordinates. Lean verifies a unique all-zero model and the exact occurrence profile `[5,5,6,6,5]`. Each degree-five variable may provide one additional positive padding literal, allowing up to three literals of padding in a fresh private block while keeping fresh variable occurrences at most six. For an original clause, a satisfying assignment therefore has a unique extension to this block; the unsatisfied assignments have no extension.

This file also compiled offline in OpenGoat's pinned Lean image (`sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`). The block is formally checked, not the general compiler or the complexity reduction. There was no OpenGoat desk submission or verdict for this standalone work.
