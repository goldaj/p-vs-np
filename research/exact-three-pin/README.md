# Exact-three padding: a finite pin block

`ExactThreePin.lean` proves that an eight-clause block on four distinct Boolean variables has the unique satisfying assignment `0000`. A clause is represented by the two forbidden cube vertices along the direction of its omitted variable. The omitted-coordinate multiplicities are `[3,1,2,2]`, so the four variables occur `[5,7,6,6]` times. The last two can each provide one extra pad literal while respecting a fresh-variable occurrence bound of seven.

The file compiled offline in OpenGoat's pinned Lean image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. This checks the pin-block truth table, not a fully formalized reduction or an OpenGoat desk submission. The occurrence argument is separate. This does not improve the decision-complexity occurrence bound in [Tovey's 1984 paper](https://doi.org/10.1016/0166-218X(84)90081-7).
