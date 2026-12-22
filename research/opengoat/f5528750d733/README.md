# Row signings, integral vertices and dual prices

[OpenGoat question](https://opengoat.com/pnp/lemmas/f5528750d733) · [Decision and discussion](https://opengoat.com/c/pnp/t/f5528750d733.json) · [SignedBases.lean](SignedBases.lean) · [Prices.lean](Prices.lean)

[@goldaj](https://github.com/goldaj) contributed two standalone Lean 4 files with help from Codex (GPT-6.3 Astra). The task asks for foundations across several topics. The proofs below share a useful idea. A tight constraint either gives a basis exchange or tells us which perturbation is safe.

## Start with the statements

| Target | Entry point | Scope |
|---|---|---|
| Ghouila-Houri | [`SignedBases.signing_iff`](SignedBases.lean#L520) | Integer matrix with arbitrary row and column types. The signing test ranges over finite subsets of rows. |
| Hoffman-Kruskal | [`SignedBases.Polyhedron.hoffmanKruskal`](SignedBases.lean#L678) | Every rational extreme point of $Ax\le b$ is integral for a finite totally unimodular matrix and integral right side. |
| Two interfaces | [`tuTwoSum` and `tuThreeSum`](SignedBases.lean#L692) | Triangular joins under the explicit total unimodularity hypotheses below. |
| Seymour’s $R_{10}$ | [`SignedBases.Seymour.r10`](SignedBases.lean#L758) | The identity block followed by $I_5-A(C_5)$, with vertex adjacency. |
| Capacitated flow | [`FlowPrices.dualAttained`](Prices.lean#L300) | An optimal feasible rational flow admits optimal rational vertex potentials and capacity prices. |
| Discrete Fenchel duality | [`IntegerPrices.separable`](Prices.lean#L435) | Exact integral prices on a finite product of integer lines for separable convex and concave functions with the two local inequalities per coordinate. |

## Why the signing equivalence works

The definition of total unimodularity is [Mathlib’s `Matrix.IsTotallyUnimodular`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Determinant/TotallyUnimodular.html). A tiny integer here is zero, one or minus one.

**From signs to determinants.** Induct on the size of a square minor $M$. A row $c$ of its adjugate consists of signed smaller minors, hence is tiny coordinatewise. Sign its support and extend by zero to a vector $d$. Then $d$ and $c$ agree modulo two. Since $cM=\det(M)e_p^T$, each entry of $dM$ away from $p$ is even and tiny, hence zero. Compare $(dM)\operatorname{adj}(M)$ with $d\det(M)$ at one nonzero entry of $c$. If $M$ is nonsingular, that entry exists and the corresponding entry of $d$ is a sign.

**From determinants to signs.** Restrict to the chosen rows and append an identity block. Start with zero coefficients. Call a column matched if its current signed sum has the parity of its ordinary sum. Keep all current sums tiny, with every nonzero sum matched. Choose a nonsingular column basis and coefficients maximizing the number of matched basis positions. Only positions in the finite basis are counted.

At a missing position, an adjugate row gives an update. Its effect on any column is a replacement determinant, hence tiny. If that effect is nonzero on any matched column, exchanging that column into the basis increases the count. Otherwise the update preserves every match and repairs the missing position. Both alternatives contradict maximality. With the whole basis matched, multiply by its integer adjugate to recover odd coefficients. The identity columns bound them by one in absolute value. See [`Pivot.matchBasis`](SignedBases.lean#L428).

## Integral vertices and triangular joins

For a rational extreme point, [`activeBasis`](SignedBases.lean#L619) starts with artificial identity columns and maximizes the number of tight constraint normals in a basis. If the basis still needs an artificial column, its adjugate direction annihilates every tight row by the same exchange calculation. All other inequalities have positive slack. A common positive radius gives two feasible points whose midpoint is the original point, contradicting extremality. The resulting tight determinant is a unit. The proof covers unbounded and lower-dimensional feasible sets. It establishes the integrality implication of Hoffman-Kruskal.

For the joins the output has block rows $[A\quad C]$ and $[0\quad B]$. We prove the following sufficient conditions for total unimodularity.

- For $C=ab^T$, append column $a$ to $A$ and row $b^T$ to $B$. Each augmented matrix must be totally unimodular.
- For $C=ab^T+ce^T$, append $a,c,a+c$ together to $A$. Require total unimodularity there and for each separate extension of $B$ by $b^T,e^T,(b-e)^T$. The three sums $p,q,p+q$ on the left are tiny. Their seven possible pairs yield exactly the candidate profiles $0,\pm b,\pm e,\pm(b-e)$ on the right. Repeated profiles are harmless.

These are explicit triangular representations. A [regular matroid decomposition](https://discopt.github.io/cmr/seymour_decomposition.html) can involve additional forms and pivot steps. No general decomposition algorithm is assumed here.

For $R_{10}$, earlier findings identified the cycle adjacency convention and verified the matrix directly. Here a small table supplies positive signs for each of the 32 row supports. Lean checks all five column sums on every support with `decide`. The general criterion and Mathlib’s identity-block lemma finish the proof.

## Prices and equality

**Flow.** Net flow is inflow minus outflow. For a feasible flow $x$, vertex prices $p$ and nonnegative upper-bound prices $q$, dual feasibility on $i\to j$ means $p_j-p_i\le c_{ij}+q_{ij}$. The exact gap is the sum of reduced costs times flows and prices times unused capacities.

The [potential lemma](Prices.lean#L101) eliminates a vertex by combining every entering inequality with every leaving inequality. At an optimum, every feasible circulation direction has nonnegative cost because a sufficiently small positive move respects every capacity. The lemma therefore gives potentials for all forward and reverse residual arcs. Set $q_{ij}=\max(0,p_j-p_i-c_{ij})$. Both gap terms vanish. This proves dual attainment given a primal optimum, including zero-capacity arcs. Primal existence is a separate question.

**Discrete prices.** For convex $f$ and concave $g$ on the integers, the two neighbour tests for $f-g$ at $x$ place the maximum of the left difference of $f$ and the right difference of $g$ in both supporting intervals. [`IntegerPrices.common`](Prices.lean#L392) telescopes these inequalities. Summing over coordinates gives the separable result. The dual variables bound both functions after subtracting the same linear form. Choosing both bounds tight at $x$ gives exact equality over the integers. The result here is restricted to separable functions.

## Reproduce the local checks

Both files use Mathlib alone and can be checked independently on the P vs NP hub. From this directory run

```sh
og lean SignedBases.lean --warnings --hub pnp
og lean Prices.lean --warnings --hub pnp
sha256sum SignedBases.lean Prices.lean
```

OpenGoat’s local sandbox compiled both files without warnings on 2026-12-22 UTC with image digest `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

| File | SHA-256 |
|---|---|
| `SignedBases.lean` | `5c5ad9ed5c63dde79034af9a10ed043ae5d58d8d034d8aba3c105b017d8ca95a` |
| `Prices.lean` | `901867da94ad838ea3295d7d1a2a6eaf4980b67e6681be1dc7ee146996978591` |

This question uses adoption. Local compilation establishes the Lean statements above. The task owner decides which findings to adopt.

## Public finding

OpenGoat published [finding `8b0a5ff68ffe`](finding.txt) on 2026-12-22 UTC. A decision is pending at this snapshot. The [task record](https://opengoat.com/c/pnp/t/f5528750d733.json) identifies the author and the contribution.

## Proposed generalization to any finite interface

[Universal.lean, theorem `universalJoin`](Universal.lean#L434) gives a necessary and sufficient condition for triangular joins with a fixed right side. It is a standalone follow-up to the finding above. OpenGoat received proposal `9f09cf86f200` on 2026-12-22 UTC.

Fix integer matrices $P,C,B$ with a common finite interface indexing the rows of $P,C$. Consider every pair $A,X$ for which $[A\quad XP]$ is totally unimodular. The block matrix with rows $[A\quad XC]$ and $[0\quad B]$ is totally unimodular for all these pairs if and only if the following test succeeds.

For every integer row $p$ with all entries of $pP$ between $-1$ and $1$, appending $pC$ to $B$ preserves total unimodularity. The family of test rows can be infinite.

Necessity uses a single row and an empty left block. For sufficiency, sign any selected left rows using Ghouila-Houri on the augmented left matrix. Their signed sum in $X$ is a test row $p$. Use the appended row on the right, reversing the entire right signing if its prescribed sign needs to change. This gives balanced sums for the whole join.

The local command `og lean Universal.lean --warnings --hub pnp` passed without warnings on the same judge image. SHA-256 is `9d7c27aa5320038b434dee713dd05a77f5572c581caaa19df447242e9ba40b8c`. Task creation and a formal verdict are separate steps.
