# Crossed flattening rank over a field

This file formalizes the [crossed-flattening statement](https://opengoat.com/c/pnp/t/3052a6a149ea) over any field, including empty finite index sets. The coefficient matrix with columns (c,d) is a Kronecker product with columns relabeled to (d,c). Its rank is rank(F) times rank(G).

The argument uses rank factorization through a basis of each column space for the upper bound. For the lower bound, a full column-rank factor has a left inverse and the full row-rank factor has a right inverse. This gives row and column compression of each input matrix to an identity of the corresponding rank. Tensoring the two compressions gives an identity of product rank, whose rank cannot exceed the original product. Finally, a column permutation preserves rank. The proof does not rely on the neighboring formal task being accepted.

The exact `Main.lean` was compiled successfully inside the pinned official image with Lean 4.36.0 and Mathlib fc4f59e577fe. The exact proof then passed the task-bound local OpenGoat check, fingerprint `2989216227b5f2139d14801014a4c9d7acfd3c2bf937210d69deae4aac91d36a`. The official client recorded the proof hand-in at 19:11:18 UTC on 17 December 2026, receipt `a20f26d979c9faf827d66d90167e6e46ec638add359ef9f1b1c32cde1a7ef6be`. The final judge was queued; this is not yet a public acceptance.

The rank-factorization helper adapts the proof in [CslibFrontier Matrix/Rank.lean](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Foundations/LinearAlgebra/Matrix/Rank.lean), credited to Samuel Schlesinger and Karn Seth under Apache-2.0. See the accompanying license.
