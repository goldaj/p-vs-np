# Binary rank test and Cartesian multilinear probes

This is a supplement to the [zero-weight support criterion](REPORT.md), not a new OpenGoat submission or formal proof. Work over a characteristic-two field. On a free component with generator coordinates v_j and target weights w_j, the local requirement is
```
sum z_j v_j = 0  implies  sum z_j w_j = 0,   for z_j in {0,1}.
```
This is precisely a linear-kernel containment over F2. It holds iff the assignment v_j ↦ w_j extends to an F2-linear map on span_F2{v_j}; equivalently the binary rank of the column vectors (v_j,w_j) equals the binary rank of the v_j alone. Over F_{2^m}, expand in any F2 basis and use ordinary Gaussian elimination, eliminating the need to enumerate subsets. Over an infinite characteristic-two field the same algebraic equivalence holds on the finite subspaces spanned by the input scalars; computational effectiveness depends on how field elements are represented.

## Cartesian probe grids

Suppose the n=2^d probes are the Cartesian product of two distinct field values alpha_i,beta_i per coordinate. In cube Lagrange basis the evaluation matrix is the tensor product of blocks
```
M_i = [[1+alpha_i, alpha_i], [1+beta_i, beta_i]].
```
Both M_i and M_i^{-T} factor coordinatewise. For each axis:

- **Both values binary:** the block is a permutation matrix. Its two matched coordinates are separate free components; the target may have either binary or nonbinary value here.
- **One value binary and one nonbinary:** the intersection support is a matching, with one active bit and one forced zero bit. The active bit is the binary probe, so validity requires the target to equal that bit in this coordinate. This follows because some product target weight in the other fiber is nonzero whenever the one-coordinate weight is nonzero (each other pair of weights sums to 1).
- **Both values nonbinary:** both supports are complete. This axis has one connected free component with column weights proportional to ((1+alpha_i)(1+beta_i), alpha_i beta_i). These follow by choosing row weights beta_i(1+beta_i) and alpha_i(1+alpha_i) and cancelling the off-diagonal term; their shared nonzero factor is alpha_i+beta_i.

Thus on the full product, free components are fibers over the fixed bits from the first two axes; the dense-axis generator on each free fiber is the tensor product of its displayed weights. To see the component structure, the intersection graph of the tensor has an edge exactly when every factor has one. On matching axes each component fixes its matched pair, while the dense axes together give a complete bipartite graph. A fiber carrying a forced bit on a one-binary axis is forced globally: choose in this factor a unilateral entry and in every other factor a bilateral entry inside the chosen component, yielding a unilateral coefficient in the product. For an active fiber the tensor of the active factor solutions gives a nonzero solution throughout. This establishes both directions, including finite fields. Apply the binary rank test separately to every free fiber. A nonzero scalar factor on w in a fiber does not affect the kernel test; fibers with all target weights zero impose no additional condition.

For example, over F4, the only pair of distinct nonbinary values is (alpha,alpha+1), giving the two generator weights equal and nonzero. Any dense axis then creates a two-point subset with generator sum zero, differing in that axis only. On any active fiber, choose the other bits with nonzero target factors. The target sum across this pair is nonzero because the two one-coordinate target weights sum to one. Hence a Cartesian grid in F4 with any dense axis is invalid for every target. Without dense axes, validity reduces exactly to matching the forced binary coordinates.
