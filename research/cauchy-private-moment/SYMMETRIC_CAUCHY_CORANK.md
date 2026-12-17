# Symmetric Cauchy matrices: exact 2d−1 edit threshold

For a totally nonsingular n-by-n matrix over a field, dropping rank by at least d>=1 requires at least **2d−1** changed entries. Equality forces the changed positions to form a matching between rows and columns. For every symmetric rational Cauchy matrix A_ij=1/(t_i+t_j) with distinct positive t_i and n>=2d−1, that lower bound is attained by exactly 2d−1 diagonal changes, dropping rank by exactly d. This is a pointwise upper bound inside the symmetric family, not a generic upper bound for two independently chosen pole sets. Independent research note and exact arithmetic, not a Lean theorem, external submission, or priority claim.

## Pointwise lower bound for all totally nonsingular matrices

Let F=UE be the edit, where the columns of U select the q touched rows and E contains their edited entries. Write e for its number of nonzero entries. The map x->Ex identifies ker(A+UE) with ker(I_q+EA^−1U), with inverse z->−A^−1Uz. In particular q>=d, rank(E)>=d, and the compressed matrix has rank at most q−d.

Suppose e<=2d−1. If q<=2d−2, put m=q−d+1, so that q−m>=m. Choose d independent rows of E. There are at most e−q non-singleton rows in E, so among these d rows at least d−(e−q)>=m are singletons. Their edited columns are pairwise distinct by independence. Select m of these rows and any m compressed columns disjoint from their row indices. The identity terms are all zero in this submatrix; what remains is an m-by-m minor of A^−1 scaled by nonzero single edits. The inverse is totally nonsingular by complementary minors. This contradicts compressed rank <=m−1. Hence q>=2d−1. Applying the same argument to the transpose proves that if there are exactly 2d−1 edits, then that many distinct rows and columns are touched. This includes d=1, for which the contradiction case q<=0 is already excluded.

## Symmetric construction by divided differences

Choose any s=2d−1 indices, let p(z)=product_i(z−t_i) over those indices, and write p(z)=P(z²)+zQ(z²) with deg P,deg Q<=d−1. No t_i is zero or the negative of another t_j, so p(−t_i)=−2t_i Q(t_i²) is nonzero. Put u_i=t_i² and f(u)=−P(u)/Q(u). Then f(u_i)=t_i. For different i,j the divided difference (f(u_i)−f(u_j))/(u_i−u_j) equals A_ij. Complete the diagonal to f'(u_i) and call the resulting s-by-s matrix N.

Multiplying row i and column j of N by Q(u_i) and Q(u_j) yields evaluation at (u_i,u_j) of

    (−P(u)Q(v)+P(v)Q(u))/(u−v).

The numerator vanishes on the diagonal, so this is a polynomial; evaluating at u=v gives the derivative value. Its degree is at most d−2 in each variable (for d=1, it is zero). Its evaluation factors through the d−1 monomials 1,u,...,u^(d−2), proving rank(N)<=d−1. A fixed off-diagonal (d−1)-square minor is Cauchy and nonsingular for d>=2, so the rank is exactly d−1. The d=1 completion has rank zero.

Differentiate p at t_i and substitute P(u_i)=−t_iQ(u_i); then
`f'(u_i)−1/(2t_i)=−p'(t_i)/(2t_i Q(u_i))=p'(t_i)/p(−t_i)`.
These diagonal increments δ_i are nonzero. Write the full inverse as A^−1=L A R with invertible diagonal L,R by the Cauchy inverse formula (the inverse has the swapped pole family; symmetry matches it to A up to scales). This identity is also derived by partial fractions in [the corank-three report](CORANK_THREE_FIVE_EDITS.md). Thus the chosen inverse block is completed to rank d−1 by diagonal corrections δ'_i=L_ii R_ii δ_i=2t_i (A^−1)_ii δ_i. Edit A itself on those s diagonal positions by adding 1/δ'_i. The compressed kernel matrix is the completed inverse block, so the new nullity is s−(d−1)=d. This produces the edit by rational operations without finding a root of an equation in the edits.

This is a Loewner/divided-difference construction; compare [Anderson and Antoulas, *Rational interpolation and state-variable realizations*](https://doi.org/10.1016/0024-3795(90)90140-8) for the classical technique. Known generic-rank results in [Gesmundo–Hauenstein–Ikenmeyer–Landsberg](https://academicweb.nd.edu/~jhauenst/preprints/ghilRigidity.pdf#page=18) concern different quantifiers. [Exact rational replay](symmetric_cauchy_audit.js) tests the symmetric A itself, the selected inverse-block scaling, exact rank change and nonzero support, including noncontiguous subsets.
