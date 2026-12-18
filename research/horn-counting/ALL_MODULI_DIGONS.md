# Modulus-preserving sparse Horn reduction with digon SCCs

For a CNF formula C and binary-encoded integer m≥2, construct in polynomial time a definite-Horn formula H with
```
#models(H) ≡ #models(C) (mod m).
```
Each variable heads one rule, bodies have width at most two, and each variable has at most four occurrences. Every nontrivial strongly connected component of the dependency graph is a digon. At m=2, the construction needs at most three occurrences. This refines [the cyclic parity reduction](CYCLIC_PARITY.md).

## 1. Controlled digon networks

Under kernel indicator equations, a variable pair is a digon. Literal reads are distributed by binary reverse copy trees made of two unary NORs per link, and clause ORs by acyclic binary NOR networks. For any integer t≥1, build a gadget G_t(z) with exactly one extension when z=1 and t extensions when z=0:
- G₁ is empty; G₂ is a↔b with an additional arc a→z. With z=1 the unique orientation has a=0,b=1; with z=0 either orientation works.
- For even t>2 use G₂ and G_(t/2) in parallel, both controlled by copies of z.
- For odd t≥3 first place one selector digon of the G₂ type. Use its b bit to control parallel G₂ and G_((t−1)/2). At z=1 the selector forces b=1 and all continuations are unique. At z=0 the two choices give 1 and t−1 extensions.

There is only one nonconstant recursive subgadget at each halving. Copying reserves one incoming wire at each source, and internal copies can feed two readers; kernel graph indegree and outdegree are at most two. Every dependency runs from a gadget toward its input, except the arcs within variable or added digons. Attach G_m to each clause OR. Then the kernel count equals the sum over source assignments of m to the power of their number of unsatisfied clauses, which modulo m is the desired CNF count.

## 2. Kernel count from weighted Horn inclusion–exclusion

Use one Horn head per kernel-graph vertex and its in-neighbors as its body. A set of chosen violated rules is consistent iff its heads form an independent set S, and the uncovered vertices U are exactly those not in S and without an arc into S. With weight t for a false bit and 1 for a true bit, the weighted Horn model polynomial is
```
Z(t) = Σ_{S independent} (-t)^|S| (1+t)^|U|.
```
Thus Z(−1) is exactly the number of kernels; evaluating at t=m−1 gives it modulo m.

Implement the false weight m−1 by attaching under each original variable a fresh unary-implication tree. If the original is true the tree is forced all true and contributes one. If false its root is free, and a tree with free-root count T has recurrence T=1+product of child free counts. A leaf gives 2 and a missing tree gives 1. To obtain T>2, if even use one child with count T−1; if odd use children with counts 2 and (T−1)/2, omitting a count-one child. This takes O(log T) nodes with at most two children. Add at most one body use to each original variable, and no new nontrivial SCC.

Taking m=2^n+1 for a source with n variables also recovers its exact count as a residue after one exact Horn-count call. Ordinary exact hardness in the earlier notes already holds acyclic; this refinement is for modular preservation while restricting the cyclic SCCs. No Lean certificate or OpenGoat submission is claimed. Independent finite scripts verify conditional gadget counts, radix ground truth and modular equality on small cases.
