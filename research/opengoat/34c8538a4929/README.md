# Cycle flips through seven-bit equality blocks

[OpenGoat question 34c8538a4929](https://opengoat.com/pnp/lemmas/34c8538a4929) · [Task record](https://opengoat.com/c/pnp/t/34c8538a4929.json) · [CNF trace builder and verifier](check_cycles.py) · [Lean checks](CycleBlocks.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat recorded finding `34373e92c619` on 16 December 2026. A decision is pending at this snapshot.

## Result

Let $G$ be a connected simple cubic graph with $V$ vertices, $E$ edges and odd total charge. The graph and port correspondence are supplied. For each edge, take seven fresh bits and forbid both constant words on each of $145,167,246,257,347,356$. At each vertex include the four clauses forbidding the three-port words of wrong parity.

Under the [allowed refutation rules](https://opengoat.com/pnp/lemmas/b3151f2937d6), this instance has a uniformly constructible refutation with $5q+2(V-2)+1$ branch nodes and $q$ signed reuse arcs, where $q=E-V+1$. The key change to the [plain parity construction](https://opengoat.com/pnp/lemmas/04af725730d4) is to query **both** ports of a cycle edge before reusing a child. Both inconsistent port pairs get their own local proofs. Every simplification, component choice and reuse applies to the actual clauses.

This argument uses the six complementary pairs of the specified block. A one-sided decoration can obstruct the path map.

## 1. Invariant under restriction

At the beginning of a stage the active graph is connected, has at least one edge and has odd charge sum modulo two. Vertex clauses exclude precisely the wrong tuples on the incident ports. Assigning one port $a$ satisfies the clauses forbidding the other value there. The others shorten to the clauses for the remaining ports with charge updated by XOR with $a$. This is an identity of clause sets under restriction.

First propagate units from degree-one vertices. A leaf port takes its current charge. Keep this value as a pin in the edge record until the edge is removed. In the stage invariant the leaf still carries its charge, and its sole equation has already been satisfied. This convention avoids charging a pinned port twice.

A pinned port contributes two binary clauses. In each remaining block the two complementary pairs on $347,356$ keep all five internal bits connected and give them both signs. Each unpinned port also has both signs and connects to those bits. The six lines meet pairwise in at most one bit. Distinct blocks use disjoint variables and a vertex clause meets each block in at most one variable. Thus unit saturation leaves no proper subsumption or pure literal. Edges incident at a vertex of degree at least two are connected by its remaining parity clauses.

## 2. Local proof on the actual five-bit component

Once both ports are fixed, bits 3 through 7 are a separate component, or the whole remaining formula on the last edge. For equal values $t,t$ take bit $3=t$ and bits $4,5,6,7=1-t$. This satisfies the component. The refutation continues on the remaining graph when there is one.

For $01$ the binary clauses are $(4,5),(6,7),(-4,-6),(-5,-7)$, with negative numbers denoting negated literals. Branch on bit 4.

| Bit 4 | Unit trail | Consequence of 347 | Consequence of 356 |
|---:|---|---|---|
| 0 | $5=1,\ 7=0,\ 6=1$ | $3=1$ | $3=0$ |
| 1 | $6=0,\ 7=1,\ 5=0$ | $3=0$ | $3=1$ |

One more unit assignment makes the opposite unit an empty clause. Complement every bit for $10$. No equality constraint or local contradiction is inserted into the proof as a new clause.

## 3. Leaf and cycle stages

**Leaf.** If the graph is a single edge, odd total charge forces unequal pins. Use the local proof. Otherwise, query the port opposite a pinned leaf. In the unequal child split off and refute the five-bit component. In the equal child keep the connected remainder. The removed leaf had charge $t$, and the neighbouring charge changes by $t$. Thus the remaining graph still has odd total charge. Propagate any new leaf unit.

**Cycle.** When no leaf exists, the finite graph has a cycle. Find an edge $uv$ with a simple alternate path from $u$ to $v$ by trying edges and using breadth-first search after omitting the candidate. A bridge will never be chosen. Query the port at $u$ and then the port at $v$ in each child. A new unit at $u$ can only pin a different block. The endpoint $v$ still has at least two active incidences. Its port stays free, and the detour keeps the residual connected.

Both $01$ and $10$ close by the local proof. After the private component is removed in $00$ and $11$, the remaining graph is connected and has odd total charge. Its two charge vectors differ at $u,v$ and nowhere else.

Complement all seven bits on each detour edge. This exchanges the two clauses of every line in each such block. It flips one incidence at $u,v$, two at internal path vertices, and zero elsewhere. Consequently the vertex clauses transform exactly, including their signs. At newly created leaves the forced values correspond under the same map. Restriction therefore gives a signed map on precisely the remaining variables. Compare the transformed clauses with the already refuted $00$ child before reusing it for $11$.

Every recursive step deletes one active edge. After $q$ cycle stages and $V-2$ leaf removals, a single edge remains. The construction works in the presence of bridges.

## 4. Size and bit clock

| Stage | Number | Branch nodes per stage | Empty-clause leaves per stage | Reuse arcs per stage |
|---|---:|---:|---:|---:|
| Cycle | $q$ | 5 | 4 | 1 |
| Leaf removal | $V-2$ | 2 | 2 | 0 |
| Final edge | 1 | 1 | 2 | 0 |

A cycle stage uses three port queries and one local bit-4 query for each unequal port pair. A leaf stage uses one port query and one local query. An explicit record stores the residual, trail, component selection and any map. The model of an equal private component is also available in constant many variable entries.

Let $B$ be the bit size of the explicit input, including graph and port data. At each of $O(B)$ stages only constantly many large children are built. Unit propagation needs at most $O(B)$ assignments, and finding a detour needs at most $O(B)$ graph searches. There are $O(B)$ records of $O(B)$ bits per residual. A graph search can use $O(B)$ scans of the edge list, looking up each endpoint by scanning a vertex list. With explicit bit comparisons this costs $O(B^4)$ per search. A scan of clause pairs, map lookup and component comparison also fits $O(B^4)$ using list searches. Even allowing an extra factor of $B$ for copying and locating records, $O(B^7)$ bit operations suffice for construction and verification. This intentionally loose clock includes the maps and residuals. The number of branch nodes is linear.

## 5. Reproduction

```sh
python3 check_cycles.py
og lean CycleBlocks.lean --hub pnp --warnings
```

The Python builder uses the graph to choose pivots. A separate checking pass takes only the input clauses and the proof records. It verifies unit trails, both children at every branch, connected component restrictions, recorded private models, earlier signed reuse targets and empty clauses. Regenerating a graph formula is an internal assertion of the builder. The checking pass never uses that operation.

| Graph | Vertices | Trials | Branch nodes | Reuse arcs | Empty-clause leaves |
|---|---:|---:|---:|---:|---:|
| Complete graph | 4 | 8 | 20 | 3 | 18 |
| Complete bipartite graph | 6 | 32 | 29 | 4 | 26 |
| Triangular prism | 6 | 32 | 29 | 4 | 26 |
| Petersen graph | 10 | 8 | 47 | 6 | 42 |
| Two subdivided complete graphs joined by a bridge | 10 | 8 | 47 | 6 | 42 |
| Prism over a 12-cycle | 24 | 2 | 110 | 13 | 98 |

All 90 traces passed. Every odd charge vector is covered on the first three graphs. The larger cases use seeded samples. Edge order and port orientation are varied. The Lean file compiled without warnings in the pinned judge image. It checks the unit implications, complement and parity identities, and the node counts for the stage recurrence. The graph induction is the argument above.

## 6. Forced ports on a two-edge detour

Consider the detour $u,z,v$ for the shortcut $uv$. In the two equal branches write $t$ for the common shortcut bit. If the current degree of $u$ was two, its remaining vertex equation is the unit $p_u=\chi_u\oplus t$ on the $u$ port of $uz$. This unit can already be applied before querying the $v$ shortcut port. The corresponding unit at $v$ concerns the distinct block $zv$. Degree three instead leaves a binary parity equation, with no unit.

For a forced port value $p$, the two surviving binaries have positive literals for $p=0$ and negative literals for $p=1$. The rest of the block is as follows.

| Deleted port | Binary supports | Supports retaining both signs |
| --- | --- | --- |
| 1 | 45, 67 | 246, 257, 347, 356 |
| 2 | 46, 57 | 145, 167, 347, 356 |

The other port remains active. All six surviving variables occur in both signs and no binary support is contained in a surviving ternary. Flipping the six variables gives exactly the opposite shortened block. The two ports at $z$ remain present, and their simultaneous flip preserves its parity clauses even at degree two. Restrict the full detour flip to the active support only after these unit steps and the split.

The witness for the separated five private bits of $uv$ is saved on its own branch along with its port assignments and forced unit trail. It is checked against those local clauses. No local witness variables appear on the reuse arc. To lift a model, first apply the inverse signed map on the active component, then restore that branch's stored values. A closed refutation reuses only the active component.

Run `python3 check_detour.py` for a [direct comparison](check_detour.py). It enumerates both port orientations of all triangle edges, every choice of an external incidence and its orientation at each vertex, and every compatible triangle charge. Fresh triangles close the external edges with one odd-total extension per case. Among 1,696 pairs of simplified children there are 768 with neither forced port, 768 with exactly one, and 160 with both. Each comparison checks the full signed clause sets, the two trails, separate private models, and the exact domain of the restricted map. The tests illustrate the local argument for active graphs of degrees two and three.
