# Inverse sparsity with one Cauchy border

**Status:** an algebraic supplement, not yet formalized in Lean and not submitted. This only treats a particular support pattern for high corank.

Let $B$ be an unscaled or nonsingular diagonally scaled Cauchy matrix, with one bordered row and column labelled 0, and let $A=B_{11}$ be its $m$ by $m$ principal block, $u=B_{10}$, $v=B_{01}$. The labels of the row and column sets need not coincide. If $T=A-\gamma uv$ is invertible, then every row and column of $T^{-1}$ has at most one zero.

Row and column diagonal scalings do not affect the zeros, so work unscaled. For a cofactor delete one row $i$ and one column $j$ of $A$, leaving a Cauchy matrix $D$. Denote the correspondingly truncated borders by $u_I,v_J$. With the border appended last, Schur complementation and the Cauchy determinant formula give
```
v_J D^-1 u_I = B_00 (1 - prod_{a in I}(x_0-x_a)/(x_a+y_0)
                         * prod_{b in J}(y_0-y_b)/(x_0+y_b)).
```
In detail, the ratio of the bordered Cauchy determinant to the determinant of $D$ is the product shown, times $B_{00}$; block elimination gives the same ratio as $B_{00}-v_JD^{-1}u_I$. Empty cofactor block for $m=1$ has determinant 1. By the determinant lemma, the cofactor vanishes exactly when $1-\gamma v_JD^{-1}u_I=0$. Each factor in the products is nonzero. As $j$ ranges, the second product runs over distinct values: it is the full product divided by a single factor, and that factor is injective as a function of $y_j$ because $x_0+y_0\ne0$. For fixed $i$ this gives at most one zero if $\gamma\ne0$, and none if $\gamma=0$. Transpose to obtain the column statement.

## Application: one cycle and one isolated edit

Suppose an invertible edit-support compression is block diagonal, with one nontrivial $m$ by $m$ block $E$ and one scalar isolated edge, and its corank test says
```
rank(B + diag(E, e)^-1) <= 1.
```
Here $B$ is a minor of the inverse original Cauchy matrix, hence a diagonally scaled Cauchy matrix (row and column poles swapped, and permutations are allowed). Its off-block vectors have no zeros. Therefore the bottom-right entry $\theta$ of the displayed rank-one matrix cannot be zero: a bottom-right anchored 2-by-2 minor would otherwise have nonzero off-diagonal product. Rank one now forces $B_{11}+E^{-1}=uv/\theta$. Consequently $E$ has at most one zero per row and column by the border lemma. If $E$ is supported on a single bipartite cycle, each row has degree two; this forces $m\le3$. In particular the nonsingular cycle-plus-isolated-edge possibility is excluded for $m\ge4$. This does not cover singular edit blocks, supports of larger degree, or other corank regimes.
