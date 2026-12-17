# Exact clause reuse on a binary tree of bounded cuts

[OpenGoat question da250791c296](https://opengoat.com/pnp/lemmas/da250791c296) · [Task and discussion](https://opengoat.com/c/pnp/t/da250791c296.json) · [Decorated cubic graph](https://opengoat.com/pnp/lemmas/d0471e91ac58) · [Parent rules](https://opengoat.com/pnp/lemmas/b3151f2937d6) · [Earlier vertex-order proof](https://opengoat.com/pnp/lemmas/45ee31d5b5a7)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

The [official decision](https://opengoat.com/c/pnp/t/da250791c296.json) accepted finding `ee441a8691a2` on 17 December 2026 at 02:07:48 UTC. Its identifier matches the contributor's filing receipt. The public task thread did not expose the original post when the decision was recorded. The result is an informal construction evaluated by adoption.

**Yes.** For a supplied rooted binary tree of cut width $k$ on the $n$ vertices, there is a refutation with

$$
O\left(n\,2^{\lfloor 3k/2\rfloor}\right)
$$

instructions. A deterministic generator using linear scans can write and verify it in $O(L^8\,2^{3k})$ bit steps for explicit input length $L$. It uses identity maps and clause reordering only. Arbitrarily unbalanced trees are allowed.

The central point of [review 11626c0685c3](https://opengoat.com/c/pnp/t/45ee31d5b5a7.json) is whether different histories reaching a child really leave the **same clauses**, including effects of early units. Section 3 proves this and Section 5 gives an example in which two exterior bits change.

## 1. Generator

Use the connected simple cubic input graph $G$, odd charge vector $c$ and the supplied decoration on every edge. Contract unary tree nodes. Let $X_a$ be the leaves below a node $a$. A sibling edge at $a$ joins the two child leaf sets. Each original edge is a sibling edge at exactly one node, the least common ancestor of its endpoints.

At an entry to $a$ keep one connected component $H$ of $G[X_a]$ with odd adjusted charge. Start at the root. Skip a node if $H$ lies in one child. Cache only at entry to a node with a sibling edge in $H$. An odd singleton closes by the empty clause.

Within an expansion take the least remaining sibling edge $e$ in the current component, using original edge indices.

1. Saturate by units, subsumption and pure deletion. Close on an empty clause. Read the unit values of any already pinned leaf ports. Branch on the other ports of $e$, applying the same simplifications after each decision. This uses at most two binary branch levels on a path.
2. With unequal pins the remaining five bits of the block are private and inconsistent. Select their clause component and give a binary truth tree using the permitted simplifications. A last component consisting of one edge with odd total charge has its two ports fixed unequally by units and closes this way too.
3. With equal pins $t,t$ the private part has a model and is separated. In the graph records delete $e$ and XOR $t$ into the charges of its endpoints. This preserves odd total charge. If the branch is still open, choose one odd connected component, breaking ties by the least vertex. Use a component split to retain its actual clauses if a split is needed.
4. Continue within this expansion while a sibling edge survives in the chosen component. Otherwise descend to the child containing that component. Before expanding a new entry compare the full residual with the one recorded at its key. A hit references an already completed proof.

Each step acts on the current CNF. Parity guides which component to refute. It is never a proof instruction. In particular no block is projected into a new relation.

## 2. Why descent finds a whole child component

Throughout an expansion every original edge internal to either child and incident to a retained vertex survives, with its other endpoint retained. This holds at entry by the component property in $G[X_a]$. We delete only sibling edges. When selecting a connected component we cannot discard the far endpoint of a surviving edge from it.

When no sibling edge remains in the selected component, connectivity puts it entirely on one side. The invariant says it has all the original edges incident to it within that side and is closed under neighbours there. Thus it is exactly one connected component of the original induced child graph, even if we discarded odd or even components early. This remains true through skipped nodes. No interior edge of that child component has been processed.

Every original edge leaving this component was processed with equal pins. Indeed, while one endpoint remains in the current component the other cannot be discarded across an unprocessed edge. The generator records these pins on its path.

## 3. From boundary data to the actual residual

For an entry component $H$, let $F$ consist of its vertices with a neighbour outside $H$. Use the node, the least vertex in $H$ and the vector $b|_F$ as key, in original names. Here

$$
b_v=c_v\oplus\bigoplus_{e\in\delta(H),\, e\ni v} t_e .
$$

At the same node the least vertex determines the whole graph component. All other charges equal the original ones. We justify that the key determines literal clauses in two stages.

### Restrict the vertex clauses

A vertex forbids precisely the assignments of wrong parity on its ports. Fixing a port to $t$ satisfies the clauses forbidding the opposite bit there. In the others it deletes that literal. The surviving clauses forbid precisely the rows of wrong parity for the charge toggled by $t$. Repeating gives the parity list on the surviving **original port names** with charge $b_v$, independent of order. An isolated vertex of odd charge produces the empty clause.

At a leaf the sole remaining port has the unit forcing $b_v$. If the leaf was created earlier, all its other incident edges had already been processed when the unit appeared. Its surviving edge is the same at entry, so its value has not changed. Once a vertex has only one edge left, that edge is the only one whose deletion could affect it again.

### Reduce the actual blocks

An intact block has complementary ternaries on $145,167,246,257,347,356$ and the positive ternary on $124$. For a two-two split on $4,\ldots,7$, one of the three matchings pairs each colour with itself, forcing its control bit to two different values. Otherwise each matching has a majority pair. Thus bits $1,2,3$ must all be opposite the majority. Equal pins $t,t$ extend with bit $3=t$ and all four other bits $1-t$.

A nonleaf parity list uses both signs on each port and spans distinct blocks. Its width is at least two. Such a clause cannot subsume or be subsumed by a clause internal to one block of width at least two. The only possible units of the remaining graph come from leaves.

In a connected component of at least three vertices no two leaves share a block. Pinning port 1 to zero gives positive binaries on $45,67,24$. The last subsumes the positive $246$. Pinning it to one instead gives negative binaries on $45,67$ and satisfies the decoration. In either case all six remaining bits have both signs, the block stays connected and there is no further unit. Swap $(1\,2)(5\,6)$ for a pin on port 2. These facts also apply when deciding the first port of a sibling edge. Any new leaf it creates pins a *different* edge. The remote port of the chosen edge remains available unless it was a leaf pin already.

If both ends become leaves on the final edge, the odd component forces unequal pins. Its two binary pairs of supports $45,67$ and $46,57$ together with the ternaries on $347,356$ connect all five private bits. The decoration is satisfied. Earlier deletion of the subsumed positive $246$ is harmless since the opposite port then satisfies it. For equal zero pins the decoration instead forces bit 4 and still subsumes the restricted positive $246$. All reductions after two pins take place within a separated private part or in the other affected vertex constraints.

Consequently, in a retained component the surviving graph contributes precisely its parity lists and internal blocks reduced by these deterministic leaf pins and subsumptions. The leaf blocks hang from the nonleaf part, which is connected. The single-edge and singleton cases were covered separately. Eager reductions elsewhere have no clauses in common with this component. Two equal keys therefore yield identical reduced clauses including any half-pinned interior edges. There is no need to assume that arbitrary CNF simplification is confluent.

## 4. Count expansions and map costs

For an active entry $(a,H)$ let $b$ count external edges, $s=|F|$ count distinct inside endpoints and $m$ count sibling edges within $H$. All external edges leave $X_a$. Each is counted once among the two child cuts and each sibling edge twice. Therefore

$$
s\le b\le k,\qquad b+2m\le 2k,\qquad s+m\le\lfloor 3k/2\rfloor.
$$

There are at most $2^{\max(s-1,0)}$ entries for this graph, since the total charge is odd and all charges away from $F$ are fixed. Within one expansion each processed edge gives at most two continuing equal pairs. The unequal cases close in bounded private trees. Even if the retained component changes, the number of unprocessed sibling edges decreases by at least one. Thus the expansion has $O(2^m)$ instructions including child references. A step changes only one block, the two endpoint lists and at most two newly forced leaf blocks. Descending through idle nodes needs no proof instruction.

The active pairs $(a,H)$ can be charged injectively to graph edges by picking any sibling edge in each. Components at one node are disjoint and every edge has a unique least common ancestor. Thus there are at most $3n/2$ such pairs. Multiplication gives the claimed instruction bound $S=O(n2^{\lfloor3k/2\rfloor})$.

Use consecutive bit names $7e+1,\ldots,7e+7$ or retain the supplied names. Cache hits compare the actual sorted clauses and use the identity map, with a backward address of $O(\log S)=O(L)$ bits. A full labelled residual or record takes $O(L^2)$ bits. One can use $O(L^6)$ elementary bit steps per call for tree scans, graph components, local reductions and canonical ordering, even using linear symbol lookups. A linear scan over at most $S$ records per call fits $O(L^6 S^2)\subseteq O(L^8 2^{3k})$ including explicit identity maps if desired. The stack has polynomial depth. The checker can use the same time bound by memoizing the first residual for each shared instruction and requiring equality on all later visits.

## 5. A concrete history collision

Use [K33.json](K33.json) with charge 1 only at vertex 3. The left child has vertices $0,1,3$ and interior edges $03,13$. The five crossing edges in order are $04,05,14,15,23$. Compare the two vectors of equal pin values

$$
00000,\qquad 11000.
$$

The two toggles at vertex 0 cancel. The left component stays odd in both cases. Its two leaves force the same two zero units, and both actual components have the very same 22 clauses after reductions. In contrast $10100$ toggles both leaves. The total is still odd but the two units change and the clauses differ. The test directly restricts the original CNF, so using total parity alone as key would fail this check.

## 6. Reproduction

[tree_trace.py](tree_trace.py) contains a deterministic writer and a separate proof checker. The checker receives the original clauses and a postorder proof. It checks every decision, unit, pure literal, binary subsumption, selected clause component and empty leaf. On repeated child addresses it compares full clause sets. It uses no graph-charge certificate. The Python implementation uses dictionaries to accelerate lookup.

```sh
python tree_trace.py --input K33.json --write proof.json
python tree_trace.py --input K33.json --verify proof.json
python tree_trace.py --ladder 12
python test_tree.py
og lean TreeBoundary.lean --hub pnp --warnings
```

Use a fresh output filename with `--write`. The ordered edge endpoints specify ports 1 and 2. The array `ones` lists the vertices of charge 1. Tree leaves are numbered from 0 to $n-1$. The pair at zero-based index $j$ in `tree` gives two earlier children of the new node $n+j$. The final node is the root.

The example yields 1,687 instructions and 28 shared references. All 28 compare different exterior pin vectors with leaves present. [test_tree.py](test_tree.py) also checks 122 runs on $K_4$, $K_{3,3}$, a cubic graph with a bridge and antipodally chorded cycles. It varies tree shape, edge order and orientation, and odd charge sets. Four deliberately invalid proofs are rejected.

[TreeBoundary.lean](TreeBoundary.lean) checks the within-child neighbour invariant, parity-row restriction, named clause equality, the exact leaf unit, preservation by a fixed reduction function, the odd key count and cut arithmetic. It passed the local Lean check without warnings. The local block analysis and the correspondence of eager reductions with the specified normal form are given in Section 3.

## A separate bound for batched comparisons

The decision mentions an audit with a polynomial times $4^k$ bound. The original generator analysis above charges a full linear scan per lookup and gives the looser $O(L^8 2^{3k})$ bit clock. Here is a separate way to see why comparisons do not require a quadratic number of pairwise tests. This is supplementary analysis of the schedule.

Give each active entry the depth of its tree node. Start with a single request at the root and move requests at idle nodes directly to the next active node or terminal. Process depths in increasing order. Before processing depth $d$, every ancestor has already emitted all its outgoing requests, each carrying a complete sorted list of the actual residual clauses and the suggested key. Sort the requests for $d$ by key and clause list. Within each equal group compare the complete strings and expand one copy. Keep a record giving the expansion identifier to each requesting location. With deterministic simplification the equal-key argument above guarantees that this grouping has the same number of expansions as the original entry cache. The expansion of a group needs no lookups inside its local tree. It only emits further requests at strictly greater depths or closes locally.

For $S$ instructions, there are $O(S)$ requests and local instruction records. Depth, clause lists, positions, identifiers and intermediate computations each have polynomial size in $L$, since $\log S=O(L)$. A scan of all records at each of at most $O(L)$ depths suffices to separate the next batch from the deferred requests. A standard merge sort on a constant number of tapes uses $O(\log(S+1))$ passes per batch. Sort the expansion identifiers back by request location to fill the references. Emit deeper entries first, using local postorder within an entry, and renumber references by the same sort and join procedure. This gives backward references. The checker can propagate clause lists in reverse topological order, grouping equal incoming addresses by the same depth schedule and comparing all actual lists before checking each expansion. No comparison depends on accepting a charge record as a proof.

Consequently this variant uses $\operatorname{poly}(L)\,S$ bit steps, hence at most $\operatorname{poly}(L)\,4^k$. This observation does not change the stated clock for the original linear-scan implementation.
