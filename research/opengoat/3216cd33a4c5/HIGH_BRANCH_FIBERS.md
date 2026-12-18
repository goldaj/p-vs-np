# Four-flat slices in the normalized 38-point branch

This addresses only the normalized 64-point branch described in [the quotient reduction](QUOTIENT_REDUCTION.md), not the full OpenGoat goal. The following analytic argument does not require the auxiliary cubic parity statement.

Write the restriction as `f(b,c)=1[b=0] xor h(c)` on B×C, two binary 3-spaces. Here `h(c)=L(c) xor 1[c=0]` for nonzero linear L, so exactly three c are h-zero. For an affine four-flat F, let d be the dimension of its projection to C; by rank–nullity `1≤d≤3` and every C-slice is a coset of a common k-space in B with `k=4−d`. Set I to 1 if that coset contains zero, 0 otherwise. Its contribution to |F ∩ {f=1}| is I at an h-zero and `2^k−I` at an h-one.

- d=1: k=3 and both slices contain all of B. The contributions are 1 for an h-zero and 7 for an h-one. Equality at two is possible exactly when both points of the projected line are h-zero. There are exactly three such lines, since every distinct pair of the three h-zeros is an affine line over F₂.
- d=2: k=2, and the projected affine plane has four points so cannot consist only of h-zeros. An h-one contributes at least three, already above the bound of two.
- d=3: k=1, and all five h-ones occur in the image. Each contributes at least one, so equality at two is impossible.

Thus the sharp minimum in this branch is two, attained by exactly three four-flats. An independent census, using the C projection, a common kernel in B, and an affine map into the B quotient to specify each flat, gives:

| d | Weight: multiplicity |
|---:|---|
| 1 | 2:3, 8:15, 14:10 |
| 2 | 4:28, 6:70, 8:252, 10:210, 12:175, 14:42, 16:7 |
| 3 | 6:21, 8:553, 10:1071, 12:147 |

The counts sum to 2,604; the proof does not depend on these counts. This argument has not yet been linked to the exact task statement in Lean.
