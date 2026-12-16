# Eight-variable width-four pinning: the minimum-parity branch is impossible at 18 clauses

**Scope.** This rules out one branch only: 18 exact-width-four clauses on eight variables with a unique all-zero solution, when the parity of the signed cover excess has Hamming weight 16. The overall optimum is still between 18 and 19. The higher weight cases are not eliminated. This is a finite arithmetic certificate with an analytic reduction, not Lean or an OpenGoat contribution.

Let M count forbidden cube coverage, D=16, f=M−1. For 18 clauses, the nonzero-point excess sums to 33. If `f mod 2` is a minimum-weight degree-four Reed–Muller word, its support A is a 4-dimensional flat through zero, hence linear. Then f=1_A+2(g−δ₀), with g nonnegative integral, g(0)=0, sum(g)=9. Let B=A-perpendicular. For every Walsh character S of weight at least five, Gauss orthogonality and the real degree bound give
```
sum_{x != 0} g(x) chi_S(x) = 1 - 8 * 1[S in B].
```
Thus the target is −7 on the high characters of B and +1 elsewhere.

Two exclusions before certificates:
1. If B has no high character, then 1_A has real degree ≤4; g−δ₀ has degree ≤4 too, but is nonzero with support at most 10, below the real minimum support 16. The real support bound follows by induction using a nonzero coordinate difference.
2. Let H be the set of high characters of B. Each has exactly one mass unit of g on its +1 side. Any odd dependency in H has a minimal odd dependent subset of size at most five in a 4-dimensional space. At every x at least one of that subset is +1, because their product is the all-one character. Total mass 9 would then be bounded by at most five. Thus all equations χ_S(z)=−1 for S∈H must be jointly satisfiable.

There are 200,787 four-dimensional subspaces of F₂⁸. Reduced-row-echelon enumeration and adjacent coordinate swaps give 106 orbits. The two conditions above exclude 98,511 subspaces; the remaining 102,276 lie in 64 orbits. For a representative per surviving orbit, treat the Fourier constraints and sum(g)=9 as an integer-coefficient equality system Mg=b. A stored signed integer vector z has Mᵀz≥0 on all 255 variables and b·z<0, so no nonnegative g can solve the system (even over the reals). The certificate search used linear programming, but the result does not trust its status: its output vectors pass all inequalities using exact integers. Exclusions and certificates are invariant under permuting the eight coordinates.

Run `python3 verify_n8_minimum_parity.py` in this directory. The [verifier](verify_n8_minimum_parity.py) independently enumerates every subspace, rebuilds the coordinate-permutation orbits and checks the [64 certificates](n8_minimum_parity_duals.json) with no solver or external Python dependency. A result about the other allowed parity weights needs a different argument.
