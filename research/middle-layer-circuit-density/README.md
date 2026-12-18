# Worst-case circuit size for arbitrary middle-layer labels

For even n=2a and W=binomial(n,a), consider Boolean functions that are zero below weight a, one above weight a, and arbitrary on the middle layer. Within a standard fixed finite basis with fan-in at most two and free fan-out, their maximum circuit complexity is **Theta(W/n)**. The upper bound uses only monotone AND/OR and constants; the lower bound even allows all two-input Boolean gates. This is a scoped, nonuniform counting result, not a superpolynomial lower bound for an explicit family, an OpenGoat submission, or a new general Shannon theorem.

## Lower bound

Topologically order s gates. A gate can choose one of a constant number of functions and two predecessors among at most n+s+2 signals. Include a final output selection. The logarithm of the number of ordered descriptions of size at most s is O((s+1) log(n+s+2)). The middle-layer family has 2^W distinct members. If s≥W the claimed lower bound is automatic, and otherwise log(n+s+2)=O(n), so some member requires Ω(W/n) gates. The same argument applies even if correctness is required only on the middle layer.

## Monotone upper bound

Split the variables into two halves. Precompute every half-monomial, reusing smaller subsets: O(2^a) gates. In stratum r, a middle-layer point is a pair of subsets of sizes r and a−r. The row set and column set each have C=binomial(a,r) members. A prescribed set of positive points is a bipartite incidence matrix between these monomials. The upward DNF contains one product per positive incidence.

Partition rows of a stratum into blocks of g=max(1,floor(log2(C)/2)). For each block, precompute the OR of every subset of its row monomials recursively, at most 2^g gates. For a block and each column, select the precomputed OR containing precisely that column's neighboring rows in the block, AND it with the column monomial, and OR the resulting products. Distributivity gives the same upward DNF on all of the cube. For C≥2^(n/4), g=Ω(n) and 2^g≤C, so this costs O(C^2/n+C) per stratum. For C<2^(n/4), use direct products; the sum of those costs is at most (a+1)2^(n/2). Since Σ C²=W and Σ C=2^a, the total is O(W/n). Finally OR with the monotone weight threshold ≥a+1, obtainable with O(n²) gates from threshold dynamic programming. It sets all upper layers to one and leaves the DNF unchanged below and on the middle layer.

The earlier unrestricted monotone gray-region realizability statement only counted labelings. This refinement matches the scale of that count with an upper bound for bounded fan-in gates. It does not assert formula size, depth, bounded fan-out, or a constructive lower bound for a named labeling.
