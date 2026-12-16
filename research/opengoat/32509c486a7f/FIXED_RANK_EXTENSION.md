# Fixed-rank Cauchy agreement: a semi-algebraic upper bound

This is a research follow-up to the rank-one survey, not another OpenGoat submission. For every fixed r≥2 and ε>0, the number of agreements of an n×n real or rational Cauchy matrix with a rank-at-most-r matrix is
`O_{r,ε}(n^(2−2/(r+2)+ε))`.
Here Cauchy poles are pairwise distinct on each side, and the two pole sets are disjoint.

Factor the competitor as u_i·v_j, padding factors to length r. Encode its agreement graph by point sets {(a_i,u_i)} and {(b_j,v_j)} in R^(r+1). All vertices on each side are distinct by the pole assumption. Adjacency is the single degree-three equation (a−b)(u·v)−1=0, irrespective of how large the factor coordinates are. No K_(r+1,r+1) occurs, since a fully agreeing rectangle would be a nonsingular Cauchy minor of size r+1 and simultaneously have rank at most r.

Apply [Fox, Pach, Sheffer, Suk and Zahl, JEMS (2017)](https://ems.press/journals/jems/articles/14758) to this bounded-complexity semi-algebraic graph with d=r+1, forbidden size k=r+1 and m=n. Replace the theorem's freely chosen epsilon by epsilon/2 to get the displayed exponent. For r=2 this is n^(3/2+ε), versus the elementary Kővári–Sós–Turán exponent 5/3. For r=1, use the direct sharp planar incidence proof instead. There is no matching lower bound here for r≥2. Constants are allowed to depend on fixed rank; this does not yield a bound at r growing with n, a circuit lower bound, or a Lean-verified result.
