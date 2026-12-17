# Unequal crossed ranks for square singular pencils with full joint support

Take 4×4 matrices A=E11+E23+E34 and B=E12+E33+E44, in one-based indices. Let the four-mode tensor have entries A_ij A_kl + B_ij B_kl. Its 12|34 flattening has rank two over every field by independence of A and B on each side.

The pencil A+tB is a direct sum of the 1×2 block [1 t] and the 3×2 block with rows [1,0], [t,1], [0,t]. It has normal rank three. The rows of A and B jointly span all four coordinates, and their columns do as well. In particular there is neither a common constant right kernel nor a common constant left kernel.

The 13|24 matrix is A⊗A+B⊗B and the 14|23 matrix, with one column ordering, is A⊗Aᵀ+B⊗Bᵀ. The exact integer elimination in [verify_singular_crossed.py](verify_singular_crossed.py) gives ranks 11 and 12. Every selected pivot is 1, so the very same elimination works over every field.

This separates the regular case sharply in dimension. If even one pencil is regular, normalize its first basis element to I over the algebraic closure, and write the crossed matrices as I⊗B0+A⊗B1 and I⊗B0ᵀ+A⊗B1ᵀ. Transpose the latter and use similarity of A and Aᵀ. Thus having both pencils regular is not needed for equality (it is needed for the previous two-identity formula). If a square singular pencil has full joint row and column supports and dimension at most three, its left/right minimal indices must all be positive, since index zero gives a common constant kernel. The left/right block counts are equal since it is square. The only possible singular type in dimension ≤3 is one size-one left block and one size-one right block, consuming dimension three. The pencil is then strictly equivalent to its transpose by interchanging blocks, so either pencil of size at most three with full support also forces crossed equality. The displayed example establishes that size four on both sides is sufficient for failure.

[Kronecker form and minimal indices](https://www.netlib.org/utk/people/JackDongarra/etemplates/node309.html). Exact example and proof discussion only; no Lean certificate or OpenGoat submission.

## Formula for pencils with only singular blocks

Write L_p(t)=[I_p 0]+t[0 I_p]. If two such blocks, of sizes p and q, have the same orientation, the tensor matrix combining their two coefficients has rank pq: for right blocks, set column coordinates i<p and j<q to obtain an upper triangular square minor with unit diagonal; for left blocks, transpose. If their orientations differ, reorder the factors to take L_p against L_qᵀ. Row (i,j) links to column (i,j) when j<q and to column (i+1,j−1) when j>0. Group by i+j and order the vertices in each group by the first coordinate. Each group is an alternating path (including isolated vertices). If p≤q, with [k]=1+…+x^(k−1) and [0]=0, the column-count polynomial less the row-count polynomial is
[p+1][q] − [p][q+1] = x^p[q] − x^q[p] = x^p+…+x^(q−1).
It is coefficientwise nonnegative. Every path can thus match all of its row vertices. The square matched submatrix has a unique perfect matching, giving determinant ±1 in every field. Therefore the mixed rank is p(q+1) for p≤q, and transposing both blocks gives (p+1)q for q≤p. Equivalently it is pq+min(p,q).

For two pencils with only singular blocks, the Kronecker block pair matrices form independent diagonal blocks after row/column permutations; sum these formulas. Transposing the second pencil exchanges its right and left index lists. In particular with one right index p and one left index r against one right index u and one left index v, the first crossed rank minus the second is min(p,v)+min(r,u)−min(p,u)−min(r,v). At (p,r)=(u,v)=(1,2), the difference is −1 as above. This does not evaluate mixed pairs involving the regular part of a pencil.
