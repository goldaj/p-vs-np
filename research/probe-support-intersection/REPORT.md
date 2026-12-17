# Probe validity with zero target weights

For [og-a79a7996c9fd](https://opengoat.com/c/pnp/t/a79a7996c9fd.json), the full nonzero-weight conclusion and the zero-coordinate extension must be distinguished. For arbitrary targets the correct graph uses the intersection of the supports of A and its inverse transpose, with unilateral nonzeros imposing zero constraints. This note gives a field-independent criterion and a characteristic-two probe counterexample to the unqualified nonvanishing requirement.

Let L be the vector space of diagonals of H for which diag(A H A^T)=0. Its orthogonal space V is exactly the v such that some u satisfies A^T diag(u) A = diag(v). Indeed a linear functional annihilating the kernel of H ↦ diag(A H A^T) factors through this map; both sides then pair with all matrix entries. Equivalent coordinate equations are
```
A_ij u_i = (A^{-T})_ij v_j.
```
If both coefficients are nonzero, connect the row variable u_i to column variable v_j by the indicated nonzero ratio. If only A_ij is nonzero, force u_i=0. If only the inverse-transpose coefficient is nonzero, force v_j=0. If both are zero, impose nothing. In each connected component of the two-sided graph, a zero constraint or an inconsistent cycle product forces every variable to vanish; otherwise choosing one scalar determines all variables and yields one generator. This works over finite fields without selecting a simultaneous generic combination. An isolated variable has the same rule with no cycle.

Let v_C denote the column part of the generator of each free component. The column supports of distinct generators are disjoint, and the remaining columns are precisely those identically zero in V. Thus validity, that w annihilate every Boolean vector in L=V^perp, holds exactly when:

1. w_j=0 on the forced columns (their singleton vectors belong to L); and
2. on each free component, every subset with sum of v_C coordinates zero also has sum of w coordinates zero.

This is local because a Boolean vector is partitioned into its restrictions to the free components and forced singleton columns, and membership in L is checked in each free component independently. If every target weight is nonzero, every column must be free. No row can then be forced: such a row has a nonzero inverse-transpose entry, and its equation would force that column. Therefore unilateral nonzeros cannot occur, the two supports coincide, and the earlier full-weight criterion follows.

## Binary target counterexample over F4

Use alpha²+alpha+1=0, one bit variable, and probes 0 and alpha. Evaluation in Lagrange basis (1−x,x) gives A=[[1,0],[1+alpha,alpha]]. For target y=0 the weights are (1,0), and validity is immediate because the first probe reads the target. But the off-diagonal equation is (1+alpha)alpha u_2=0, so u_2=v_2=0 in every diagonal solution. The original support graph of A is connected. Therefore the inverse transpose changes the relevant graph; the condition requiring a solution with every entry nonzero fails when binary targets are admitted.

[Exact F4 check](audit.js) tests all 180 invertible 2-by-2 matrices and all 16 target vectors, comparing the original Boolean-diagonal test to the corrected graph criterion (2,880 pairs). The general argument above is algebraic; no Lean verification or OpenGoat verdict is claimed.
