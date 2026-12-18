# Sparse definite-Horn model counting: three boundaries

Here a rule is an implication from a conjunction of zero or more Boolean antecedents to a positive head. Count assignments of all listed variables. These are mathematical proofs and finite regression checks, not Lean certificates or OpenGoat verdicts.

## Exact counting is hard with unique heads, binary bodies and logarithmic depth

Start with a simple cubic graph G on n vertices and m edges. For each vertex use one Boolean variable. For each edge uv create a fresh root with rule `u AND v -> root`; attach a disjoint complete binary tree of height h beneath the root using one unary implication from each tree parent to each child. Set h=ceil(log₂(n+1)). Every variable is head at most once and occurs at most three times total. Bodies have width at most two and the dependency graph has logarithmic height.

A tree whose root is forced true admits one assignment. If it is free, the number B_h satisfies B_0=2 and B_{h+1}=1+B_h², hence B_h≥2^(2^h)>2^n. The Horn count equals Σ_j c_j B_h^(m−j), where c_j counts sets of graph vertices inducing exactly j edges. All digits c_j are at most 2^n, so a single exact Horn count yields every c_j, including c_0=#IS(G). Construction, evaluation of the radix and decoding cost polynomial time. This gives #P-completeness under polynomial-time counting reductions by [Greenhill, Section 3](https://web.maths.unsw.edu.au/~csg/papers/complexity.pdf), plus membership in #P. No approximation claim follows from recovering low-order digits.

## Parity is easy for acyclic unique-head instances

In the inclusion-exclusion sum over violated rules, chosen violations force each chosen head false and each chosen rule's antecedents true. Inconsistent selections contribute zero. A consistent selection leaving free variable set U contributes (−1)^s·2^|U|, where s is the number of chosen violations.

For fixed U the consistent selection, if any, is unique and computable in reverse topological order (heads before all their prerequisites). If a later processed chosen violation forces v true, reject when v∈U, otherwise never choose the rule headed by v. If v is not forced true and v∈U, do not choose its rule. Otherwise it must be forced false, so choose its unique head rule if present, or reject if absent. Choosing the rule marks all its antecedents as forced true. This procedure is necessary at every step and suffices at the end; thus all consistent selections are counted once. Parity uses only U=∅. More generally modulo 2^k, enumerate only U of size <k. The number of reverse scans is Σ_{i<k} binom(n,i), polynomial for fixed k and not asserted to be fixed-parameter tractable.

## Exact counting is easy when each variable appears in at most one body

Multiple rules may share a head; arbitrary widths and cycles are allowed. First remove tautologies whose heads appear in their own bodies. The dependency graph, with edges from body variables to heads, has outdegree at most one. A component is a rooted in-tree or directed cycle with in-trees attached.

Compute conditional counts from tree leaves. Given the head true, each incoming rule's body group contributes the product of total subtree counts. Given the head false, that group's contribution is the same product minus the product of true-root subtree counts, excluding precisely the all-true body case. Groups are disjoint because each variable occurs in at most one body. Multiply group contributions. A fact is an empty group, so forbids the false head. For a cycle, fixing its predecessor bit in the relevant group gives a factor one to the total and that bit to the all-true product. These local conditional weights form two-by-two transition matrices; the trace of their product sums over the consistent cycle assignments. This uses a linear number of arithmetic operations and polynomial bit complexity.

## Reproduction and limits

`node verify.mjs` checks the modular algorithm against full assignment counts (1,000 deterministic seeded formulas and 6,500 instances of a modulus), and checks the conditional factorization for unique-antecedent cases (1,250 seeded formulas, including 289 cyclic components). The verifier explicitly sums over cycle bits as an independent finite reference for the transfer rule. The exact hardness argument is the explicit radix reduction above, not inferred from the regression. No implication about P vs NP, no Lean formalization, and no submission to a task with unrelated scope.
