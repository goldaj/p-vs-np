# Exact number of width-two coordinate kernels at any ambient dimension

Fix a nonzero symmetric Boolean function of GF(2) degree d in n variables. Every term may ignore an arbitrary pair of variable positions. For n≥d+2 set r=n−d−1, and write n=ar+b with 0≤b<r. The exact minimum number of terms is

    (r−b) * binom(a,2) + b * binom(a+1,2).

For n≤d+1 no such representation exists (there is no permitted support covering all degree-d monomials).

By the [transversal criterion](COORDINATE_KERNEL_OPTIMALITY.md), the family of ignored pairs must have vertex cover at least d+1. Interpret the pairs as graph edges and discard duplicate terms by XOR-ing them within their same kernel. The independent-set number must be at most r, equivalently the complement has no clique of size r+1. Turán's theorem (P. Turán, *An extremal problem in graph theory*, 1941) says the complement has at most as many edges as the balanced complete r-partite graph. Its complement consists of r disjoint balanced cliques. Counting its edges yields the displayed value and realizes the required transversal number. This covers dense budgets as well as sparse extra terms.

## Boundary for larger kernels

For h-element kernels, an edge hypergraph H must have independence number at most r=n−d−1, i.e. every (r+1)-set contains at least one h-edge. Thus the exact term count is binom(n,h) minus the extremal edge count of an h-graph with no complete h-graph on r+1 vertices. At h=3,n=d+4 this is the tetrahedron forbidden-hypergraph extremal problem as n varies, not a direct use of ordinary graph Turán. When r<h−1 a representation is impossible; when r=h−1 every h-set must be a kernel.

The attached independent complete enumeration checks the graph formula on 33,867 labeled graphs through six vertices. No Lean certificate or OpenGoat submission is claimed. This is a fixed-table exact expansion, not a lower bound for all approximate MOD3 decompositions.
