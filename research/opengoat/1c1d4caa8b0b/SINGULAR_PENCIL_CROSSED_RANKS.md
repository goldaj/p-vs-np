# Unequal crossed ranks for square singular pencils with full joint support

Take 4×4 matrices A=E11+E23+E34 and B=E12+E33+E44, in one-based indices. Let the four-mode tensor have entries A_ij A_kl + B_ij B_kl. Its 12|34 flattening has rank two over every field by independence of A and B on each side.

The pencil A+tB is a direct sum of the 1×2 block [1 t] and the 3×2 block with rows [1,0], [t,1], [0,t]. It has normal rank three. The rows of A and B jointly span all four coordinates, and their columns do as well. In particular there is neither a common constant right kernel nor a common constant left kernel.

The 13|24 matrix is A⊗A+B⊗B and the 14|23 matrix, with one column ordering, is A⊗Aᵀ+B⊗Bᵀ. The exact integer elimination in [verify_singular_crossed.py](verify_singular_crossed.py) gives ranks 11 and 12. Every selected pivot is 1, so the very same elimination works over every field.

This separates the regular case sharply in dimension. If even one pencil is regular, normalize its first basis element to I over the algebraic closure, and write the crossed matrices as I⊗B0+A⊗B1 and I⊗B0ᵀ+A⊗B1ᵀ. Transpose the latter and use similarity of A and Aᵀ. Thus having both pencils regular is not needed for equality (it is needed for the previous two-identity formula). If a square singular pencil has full joint row and column supports and dimension at most three, its left/right minimal indices must all be positive, since index zero gives a common constant kernel. The left/right block counts are equal since it is square. The only possible singular type in dimension ≤3 is one size-one left block and one size-one right block, consuming dimension three. The pencil is then strictly equivalent to its transpose by interchanging blocks, so either pencil of size at most three with full support also forces crossed equality. The displayed example establishes that size four on both sides is sufficient for failure.

[Kronecker form and minimal indices](https://www.netlib.org/utk/people/JackDongarra/etemplates/node309.html). Exact example and proof discussion only; no Lean certificate or OpenGoat submission.
