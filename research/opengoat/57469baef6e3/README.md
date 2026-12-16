# The shift parity test, separated from the rainbow obstruction

[Survey brief](https://opengoat.com/c/pnp/t/57469baef6e3) · [Parent question](https://opengoat.com/c/pnp/t/cfc3f00cb93c). These are exact reductions and a small-matrix check, not a resolution of the parent question or a Lean certificate.

Index the rows and columns of the biadjacency matrix (A) by the two shores. Write (a_i,b_i), (i=0,1,2), for the designated terminals and (D) for the matrix that is one exactly at ((a_i,b_j)) with (i\ne j). These six positions are distinct. In characteristic two, the permanent and determinant coincide, so the parity of (P_{ij}) is the corresponding cofactor. In the formal polynomial determinant over `F₂[t]`, choosing a single (t) in the Leibniz expansion gives
[
  \Delta=\sum_{i\ne j}P_{ij}=[t]\det(A+tD)=\operatorname{tr}(\operatorname{adj}(A)D).
]
The two shift sums differ by this quantity modulo two. In particular evaluating at (t=1) is not in general a substitute for extracting the coefficient. For reference on this formal use of multilinearity, see [Jacobi's determinant formula](https://assets.cambridge.org/97811087/92042/excerpt/9781108792042_excerpt.pdf#page=7); the derivation here does not divide by factorials or require characteristic zero.

| Corank | Exact odd-discrepancy condition |
|---|---|
| 0 | The six inverse entries ((A^{-1})_{b_j,a_i}), (i\ne j), have odd sum. Factor (`A+tD=A(I+tA^{-1}D)`), or solve three linear systems against the coordinate vectors (e_{a_i}). |
| 1 | If (l) and (r) are the unique nonzero left and right null vectors, then `adj(A)=r l^T`. Columns and rows lie in the two kernels and some cofactor is nonzero. Put (u_i=l_{a_i}), (v_i=r_{b_i}). The test is `(u_0+u_1+u_2)(v_0+v_1+v_2)+u\cdot v=1`. |
| ≥2 | All ((n-1))-minors vanish. The discrepancy is always even. |

For corank one, (v=000) or (111) is never odd. For each of the other six vectors, ((J+I)v) has two ones, at (p,q); the four choices of (u) with (u_p\ne u_q) are exactly the odd cases. Equivalently, if (v) has weight one the two coordinates are the complement of its support, and if (v) has weight two they are its support. This gives 24 forbidden ordered triples-pairs if the parent implication is true. These are parity patterns, not statements about positivity over the integers.

## Graph-side test for double failure

Let (G_s) be a cubic shifted completion and (N_s) be its three new edges. Enumerate perfect matchings (M) of (G_s) meeting (N_s) in exactly one edge. They are counted exactly by the three (P_{i,i+s}): forcing that edge deletes its endpoints, and forbidding the other two leaves (H). The complement (G_s-M) is a union of even cycles. Assign (M) the first color. The two remaining new edges can have different colors if and only if either they lie in different cycles (independent choices of alternation), or they lie in opposite parity positions of their common cycle. Conversely every rainbow coloring has such a matching as one of its color classes. Thus failure of this shift is precisely the universal same-cycle/same-parity condition on this family, even if the other edges or cycles are numerous. Apply it separately to both shifts.

The missing implication is that among graphs obeying that universal test on both shifts, the one-four-cycle and small-cut promises and positivity, neither the nonsingular odd inverse pattern nor the 24 corank-one patterns can occur. The algebra alone does not establish that implication. The cycle test is a separate exact filter for searches or future proof obligations, including graphs where both failure claims must be independently certified.

## Finite algebra check

Run `node check.js`. All 65,536 binary 4×4 matrices are checked at the first three terminal positions. Summing six single-entry determinant differences agrees with the cofactor sum, and in corank one with the two null vectors. Odd counts by corank 0/1/≥2: 9,984 / 16,128 / 0. All 24 odd terminal pairs occur in unconstrained matrices. This enumeration uses no graph promises, so it is not evidence against the parent implication.
