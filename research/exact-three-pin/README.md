# Exact-three padding: a finite pin block

`ExactThreePin.lean` proves that an eight-clause block on four distinct Boolean variables has the unique satisfying assignment `0000`. A clause is represented by the two forbidden cube vertices along the direction of its omitted variable. The omitted-coordinate multiplicities are `[3,1,2,2]`, so the four variables occur `[5,7,6,6]` times. The last two can each provide one extra pad literal while respecting a fresh-variable occurrence bound of seven.

The file compiled offline in OpenGoat's pinned Lean image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. This checks the pin-block truth table, not a fully formalized reduction or an OpenGoat desk submission. The occurrence argument is separate. This does not improve the decision-complexity occurrence bound in [Tovey's 1984 paper](https://doi.org/10.1016/0166-218X(84)90081-7).

## Improved five-variable block

[`PinsAtMostSix.lean`](PinsAtMostSix.lean) checks a nine-clause block on five variables. Masks give the three distinct coordinates of each clause and the rejected assignment on those coordinates. Lean verifies a unique all-zero model and the exact occurrence profile `[5,5,6,6,5]`. Each degree-five variable may provide one additional positive padding literal, allowing up to three literals of padding in a fresh private block while keeping fresh variable occurrences at most six. For an original clause, a satisfying assignment therefore has a unique extension to this block; the unsatisfied assignments have no extension.

This file also compiled offline in OpenGoat's pinned Lean image (`sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`). The block is formally checked, not the general compiler or the complexity reduction. There was no OpenGoat desk submission or verdict for this standalone work.


## Degree-five variant

The new [Lean certificate](PinsAtMostFive.lean) checks an eleven-clause, seven-variable exact-width block with unique all-zero model and occurrence profile `[3,5,5,5,5,5,5]`. The first variable may pad two distinct clauses with no duplicate variable in a clause; using a fresh block per padding slot makes a direct parsimonious compiler. Keep declared variables after deleting tautologies and repeated literals. In a width-at-most-three input with m clauses, there are at most 3m padding slots, so the construction uses at most n+21m variables and 34m clauses. The extension is unique for each satisfying input assignment. This compiler argument is mathematical; Lean checks the finite block only. The table was found by a parallel search and checked independently over 128 assignments.

Compiled with `og lean PinsAtMostFive.lean --hub pnp --warnings` against official offline judge image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` on 16 December 2026. SHA-256 of the checked source: `0a941b208007dd1323a87ac840898fba55ba5f08d3313a3c13752ec2f4a60801`. No OpenGoat desk submission or verdict.

## Seven variables are necessary for the degree-five block with a spare occurrence

The scope is an exact-width-three CNF with three distinct variables in each clause, unique model all zero, occurrence cap five, and at least one pinned variable used at most four times. The seven-variable construction above supplies it. The lower bound below is a mathematical proof; the finite Lean file does not yet formalize it.

### Nine clauses cannot pin all-zero on N ≥ 6, even without an occurrence cap

Put m=2^(N−3). A forbidden cube has m points. For nine clauses, all nonzero assignments must be covered, the origin is uncovered, and the total excess incidences over one per nonzero assignment are 9m−(8m−1)=m+1. Over F₂ let p be one plus the sum of the nine cube indicators. It has degree at most three, p(0)=1, and its values off the origin give the parity of the excess. Thus its support S has even weight at most m+2 (even since every monomial of degree less than N sums to an even integer on the cube).

For any shift a that is not a period of p, the Boolean derivative p(x)+p(x+a) is a nonzero polynomial of degree at most two. Its weight is either 2m or at least 3m. To see the gap, for a quadratic q square the Walsh sum W=∑_x (−1)^q(x). Writing the second variable as x+a reduces the inner sum to the linear character of the polar B(x,a). Only shifts in the radical remain, each contributing 2^N times a sign. On the radical those signs form a character, so W² is zero or 2^N times the radical size, a power of two. In the non-affine case a nonzero alternating polar has rank at least two, hence |W|≤2^(N−1); if strictly smaller and nonzero, its next possible magnitude is at most 2^(N−2). The affine cases are balanced or constant. Since wt(q)=(2^N−W)/2, the claimed gap follows for nonzero q.

The derivative weight is 2(|S|−|S∩(S+a)|). There is a nonperiod because p is not constant, so |S|≥m. When |S|=m+2, every nonperiod derivative must have weight 2m, since 2m+4<3m. Thus each nonperiod shift has an intersection of size two. If there are h periods, double-counting pairs in S gives

```
(m+2)^2 = h(m+2)+(2^N−h)·2 = hm+2·2^N.
```

This is impossible modulo m≥8. Therefore |S|=m. For this weight any intersecting shift is a period. As 0∈S, the periods are exactly S, making S a linear subspace. The m−1 positive points of S have odd excess and all other positive points have even excess. Compared with one excess on each of those m−1 points, precisely two more excess incidences remain, both on the same nonzero assignment. Choose a coordinate where it is 1. The excess in that slice must be divisible by 2^(N−4): each forbidden cube meets the slice in zero, 2^(N−4), or 2^(N−3) points, and the baseline 2^(N−1) is also divisible. But S contributes either zero or 2^(N−4) points in the slice, and the extra two then contradict divisibility.

### Conclude the minimum

At least eight clauses are needed by volume. For N≥5, eight clauses are also impossible: there is exactly one excess incidence, and on every coordinate-one slice the same divisibility forces that excess to be zero. The repeated assignment would have to be the origin, which no forbidden cube covers. Thus with N≤5 the number of degree slots does not suffice: N=3,4 need at least eight clauses; N=5 needs at least nine. Width three is impossible for N<3. At N=6, the preceding proof forces at least ten clauses, which already consume 30 degree slots, and none can be left spare under cap five. This proves seven variables are minimal in the stated spare-occurrence model. It does not rule out a six-variable ten-clause unique pin with no spare occurrence, or minimize clauses among all seven-variable blocks.
