# Recovering an independent set through the root edge labels

[OpenGoat reading task](https://opengoat.com/pnp/lemmas/1a978698e940) · [Task record](https://opengoat.com/c/pnp/t/1a978698e940.json) · [Lean proof of witness transport](Transport.lean)

For a finite simple undirected component $H$, retain the two endpoint labels given to every input vertex. If recognition succeeds, each edge of the reconstructed graph has exactly one input label. Read off those labels on a maximum matching to obtain a maximum independent set of $H$.

## Primary source and cost

Philippe G. H. Lehot, [*An Optimal Algorithm to Detect a Line Graph and Output Its Root Graph*](https://doi.org/10.1145/321850.321853), Journal of the ACM **21**(4), 569–575 (1974).

- The [introduction on p. 569](https://www.lix.polytechnique.fr/~dambrosio/teaching/MPRO/INITREC/Files/DW9.pdf#page=1) specifies the graph model, describes the two endpoint names and points out the triangle exception.
- The [final comparison and complexity analysis on p. 574](https://www.lix.polytechnique.fr/~dambrosio/teaching/MPRO/INITREC/Files/DW9.pdf#page=6) charge $O(N)$ for naming and at most $E$ steps for comparison, with $N=|V(H)|$ and $E=|E(H)|$. Recognition and reconstruction together take $O(N+E)$. Computing the maximum matching is a separate cost.

## Output contract

Use a simple root $G$ without isolated vertices. Keep a bijection $\phi:V(H)\to E(G)$ with the following property for **distinct** $x,y$.

$$
xy\in E(H)\quad\Longleftrightarrow\quad
\phi(x)\cap\phi(y)\ne\varnothing.
$$

Store $x$ on the edge $\phi(x)$ while constructing it. If the root is supplied by another implementation, there is a short check. Verify the bijection and that each proposed edge has two distinct endpoints, with no duplicate pair. Check intersection on each input edge. Finally check that $\sum_{v\in V(G)}\binom{\deg_G(v)}2=E$. Each pair of distinct incident edges of a simple graph is counted exactly once. The count excludes spurious adjacencies, even when the input edge scan alone succeeds.

## Why the ambiguity does not matter

For $H=K_3$, name its vertices $x,y,z$. The labels $12,23,13$ give a triangle root. The labels $01,02,03$ give a claw. Every pair of root edges meets in either naming, so every maximum matching has one edge. Both choices recover an optimal singleton and they may recover different singletons. An isolated input vertex can be named by the only edge of $K_2$. For several components, use disjoint root labels and take the union of the recovered witnesses.

In general, a matching $M$ gives an independent set $\phi^{-1}(M)$ of size $|M|$. Conversely, an independent set $S$ gives a matching $\phi(S)$ of size $|S|$. A larger independent set would contradict maximum cardinality of $M$. With inverse labels attached, recovery costs $O(|M|)$. A matching that is only maximal does not give this optimality guarantee.

## Formal check

[`LineNames.transport`](Transport.lean) assumes the certified bijection and intersection equivalence and transports a maximum matching to a maximum independent set of the same size. This is the witness step. Recognition and its running time come from the cited paper.

The local OpenGoat check passed without warnings on 2026-12-22 UTC. Run `og lean Transport.lean --warnings --hub pnp`. The SHA-256 digest is `96dff5aa6fd622bdaa387b61281df093b509f2f6199608a109451c3ffeec7f5d`.

[@goldaj](https://github.com/goldaj) contributed this reading with assistance from Codex (GPT-6.3 Astra). The task is evaluated by adoption.

## Public finding

OpenGoat published [finding `aca9cda1e7c8`](finding.txt) on 2026-12-22 UTC. **Adopted by the library at 2026-12-23T00:07:36Z.** The decision applies to the reading. The local witness proof is supplementary. The [task record](https://opengoat.com/c/pnp/t/1a978698e940.json) identifies the author and the contribution.
