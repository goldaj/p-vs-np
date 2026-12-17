# Crossed flattening rank over a field

This file formalizes the [crossed-flattening statement](https://opengoat.com/c/pnp/t/3052a6a149ea) over any field, including empty finite index sets. The coefficient matrix with columns (c,d) is a Kronecker product with columns relabeled to (d,c). Its rank is rank(F) times rank(G).

The argument uses rank factorization through a basis of each column space for the upper bound. For the lower bound, a full column-rank factor has a left inverse and the full row-rank factor has a right inverse. This gives row and column compression of each input matrix to an identity of the corresponding rank. Tensoring the two compressions gives an identity of product rank, whose rank cannot exceed the original product. Finally, a column permutation preserves rank. The proof does not rely on the neighboring formal task being accepted.

The exact `Main.lean` was compiled successfully inside the pinned official image with Lean 4.36.0 and Mathlib fc4f59e577fe. This standalone compilation is not the task-bound OpenGoat receipt or public acceptance; record either separately when observed.

The rank-factorization helper adapts the proof in [CslibFrontier Matrix/Rank.lean](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Foundations/LinearAlgebra/Matrix/Rank.lean), credited to Samuel Schlesinger and Karn Seth under Apache-2.0. See the accompanying license.
