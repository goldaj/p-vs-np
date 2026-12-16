# Disconnected BC projection forces a unit deletion

[Originating survey](https://opengoat.com/c/pnp/t/88dfd1da22f5) · [Parent question](https://opengoat.com/c/pnp/t/77b8b2829c28)

Let `T` satisfy the parent's full-row-rank and integral-right-inverse assumptions. Include every B and C vertex in the projection, even if it is isolated. If this projection is disconnected, it has exactly two connected components. Delete any one A column and one B/C column from each component. The retained square matrix has determinant ±1. This removes the disconnected case from the search; it does not settle the connected case or give a height-one inverse.

## Integral kernel proof

For each component `J`, the vector `s_J` is +1 on its B vertices, −1 on its C vertices, and zero elsewhere. Every row meets one BC edge, so `T s_J = 0`. Include `s_A`, equal to 1 on A, 0 on B, and −1 on C, which is also a kernel vector. The component vectors have disjoint support, and only `s_A` is nonzero on A. They are independent. If there are `k` components, `k+1 ≤ 3`; disconnected means `k = 2`.

Let the three anchors be `a ∈ A`, `v_1 ∈ J_1`, and `v_2 ∈ J_2`. The evaluation matrix of `s_A, s_J1, s_J2` on these anchors is triangular with diagonal `1, ±1, ±1`, so any integer anchor values can be prescribed by an integer kernel correction. For each integer target, choose an integer preimage using the original right inverse and correct its anchors to zero. Therefore the retained square matrix is onto over the integers and has determinant ±1.

## Spanning-forest elimination

Choose one listed triple row per forest edge and root each tree at its chosen anchor. A forest edge supplies a `+1` pivot at its nonroot child: the tree equation solves for that child in terms of its parent, an A variable and the target. Process children after parents; the corresponding forest-row/child-column matrix is unit triangular in that order. There are `|B| + |C| − k` such pivots. After eliminating them, there are `|A| + k − 3 = |A| − 1` residual row equations when `k = 2`. Each remaining BC edge is internal to one tree. The signed root terms cancel when the two endpoints are substituted, so these rows use only the residual A variables. Anchor one A vertex. This agrees with the kernel proof and uses integer operations throughout.

An isolate is itself a component and is its own anchor: its shift is ±1 on a zero column and contributes no forest edge. Without integral surjectivity the same kernel proof gives a nonsingular deletion over the rationals, not necessarily a unit determinant. The parent example in the connected case is not contradicted.

Status: mathematical argument for a survey, not a Lean submission.
