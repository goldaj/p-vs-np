# Multi-scale rigidity transfer by dyadic wire tails

**Status:** written proof, not currently Lean-checked; weaker than the known asymptotic depth-two superconcentrator bound. It answers the mechanism question of how to sum multiple rigidity scales without claiming their selected wire sets are disjoint.

Suppose a depth-two linear factorization has rank-one terms with nonincreasing wire totals w_1,w_2,... (pad with zeros), and total W. For each dyadic rank r=2^j, comparison to the sum of the first r terms gives

    4 R(r) <= sum_{i>r} w_i²,

where R(r) is the edit rigidity. This holds since the omitted rank-one supports have areas at most w_i²/4, and the changed entries are contained in their union.

For k≥0, write B_k = sum of w_i for 2^k < i ≤ 2^(k+1). For k≥1 every term in band k is at most B_(k-1)/2^(k-1) by monotonicity of the wire totals. Thus the squared mass in band k is at most 2^(2-k) B_(k-1)². For any j≥1,

    sqrt(2^j R(2^j))
      <= (1/2) sqrt(sum_{k>=j} 2^j * 2^(2-k) B_(k-1)²)
      <= sum_{k>=j} (1/sqrt(2))^(k-j) B_(k-1).

The last step is the inequality between l2 and l1 for nonnegative numbers. For any set J of positive dyadic exponents, swap the finite nonzero sums. Each disjoint band B_(k-1) is charged at most the geometric sum 1/(1-1/sqrt(2)), not once at full weight per scale. Since the B bands are disjoint, this proves

    W >= (1-1/sqrt(2)) * sum_{j in J} sqrt(2^j R(2^j)).

This uses only the ordered support totals and a summable kernel. It does not sum the same r-top-gate wire count repeatedly.

For the known [Lean-verified Cauchy rigidity lower bound with constant 1/24](https://opengoat.com/c/pnp/t/fa09e26dd1ed.json), choose J={j: log2 n ≤ 2^j ≤ sqrt(n)}. Each term in the sum is at least n sqrt(log2(n)/48); the number of terms is floor(log2(n)/2)−ceil(log2(log2(n)))+1, at least log2(n)/8 when log2(n)≥16. Hence this proof gives an explicit Ω(n(log n)^(3/2)) floor through rigidity alone. The proposed 1/4 bound improves the constant in this consequence, but is not required for the asymptotic implication.

For comparison, full nonsingularity forces a depth-two superconcentrator via vertex-disjoint paths (see [Kumar and Volk 2020, §1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol169-ccc2020/LIPIcs.CCC.2020.5/LIPIcs.CCC.2020.5.pdf)), and the known [Radhakrishnan–Ta-Shma bound](https://epubs.siam.org/doi/10.1137/S0895480197329508) is Ω(n log² n / log log n). This note does not improve that result, settle a larger-depth wire bound, or separate P from NP.
