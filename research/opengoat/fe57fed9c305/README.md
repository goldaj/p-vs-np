# A 22n-leaf binary refutation of the hidden odd cycle

[OpenGoat question fe57fed9c305](https://opengoat.com/pnp/lemmas/fe57fed9c305) · [Task record](https://opengoat.com/c/pnp/t/fe57fed9c305.json) · [Signed decoder and replay](check_trees.py) · [Tree proof in Lean](CycleTree.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `5ee890f0178e`](finding.txt) on 16 December 2026. A decision is pending at this snapshot.

**For every odd $n\ge5$, an adaptive query tree has exactly $22n$ leaves and depth at most $7+\lceil\log_2 n\rceil$.** The input may permute names, flip any variable throughout the formula and reorder the clauses and their literals. Every leaf identifies a falsified original clause. No cache or inferred clause is needed.

This resolves the adaptive-order test for the [ring and selector family](https://opengoat.com/pnp/lemmas/e2df6322227c). The [general 3-CNF question](https://opengoat.com/pnp/lemmas/b3151f2937d6) remains open. The proposal `d40257d66879` on this task describes a more general search for bounded windows. The [verified eight-variable implication](https://opengoat.com/pnp/lemmas/e3a7ade15bfb) gives the local obstruction. Here we recover this particular family explicitly and give the query at every node.

## 1. Recover the signed instance

Pair each clause with its literalwise complement when present. A support means the set of its variables. The unpaired triples are exactly the $16n$ positive ring triples with offsets $0,3,6$. They reveal both the ring variables and their positive orientations. A marked positive literal on a paired support selects the positive clause and orients its other two literals. Continue to exhaustion. The paired supports connect the full ring by steps 2 and 5, attach all selectors and connect the core through the tag. Reject incompatible assignments.

* **Ring.** Among unpaired triples the pairs appearing twice are exactly the edges $E_i=\{y_i,y_{i+3}\}$. Each has a unique completion $y_{i-2}$ in an all-ring paired triple, since the paired offsets are $0,2,5$. Among the paired supports meeting the ring in exactly two points, only the tag uses an edge $E_i$. Its non-ring point is point 4 of block zero.
* **Indices.** Try both directions for the ordered tag edge $(y_0,y_3)$. Extend a directed edge $E_i$ to $E_{i+3}$ by taking the other neighbour of its second point. The paired completions of the two edges in order give $(y_{i-2},y_{i+1})$, the directed edge $E_{i-2}$. Propagate by a queue, checking consistency. Since $3-2=1$, this reaches every index even when $3\mid n$. Read each selector from the eight disjoint consecutive pairs in its block.
* **Core.** Drop the supports touching the ring and count each opposite pair once. Write $a,b,c,d,e,f,g$ for points 1 through 7 in a [punctured Fano block](https://opengoat.com/pnp/lemmas/69d05a2078b8). Each $c$ is characterized by degree 2. Its four neighbours are precisely $d,e,f,g$. In the graph where sharing a triple gives adjacency, the common neighbours of those four are $a,b,c$. The first two have degrees 4 and 3 in the triple system. The only common neighbour of $a,b$ outside the block is the next $a$. Follow this successor relation from the tagged block. Require one cycle of odd length $n\ge5$.
* **Final check.** Test the 24 orders of the four remaining points separately in each block, with the tag pinning $d$ in block zero. The other blocks have no external constraints on those four points. Require a bijection on actual names. Regenerate all $78n+2$ clauses over $24n$ variables and compare the entire signed multiset. This also rejects malformed instances. A general solver can fall back to ordinary branching when recognition fails.

## 2. Construct the tree

Read $a_0$. Regard the cycle as an interval $[0,n]$ whose endpoints are the same variable. Their XOR differs from the odd length parity. Bisect at an interior anchor. Exactly one half has inconsistent endpoint XOR because the two parity discrepancies XOR to one. The two possible answers choose different halves. Retain the inconsistent half. No interior anchor of that interval has been queried.

At length one the endpoint values coincide, say $a=a'=t$. Query $b$. Answer $t$ closes the join $aba'$. Otherwise $b=\neg t$ and we query $d$.

| Value of $d$ | Next three queries | Only answers avoiding immediate closure | Triples closing the other answers |
|---|---|---|---|
| $t$ | $e,g,f$ | $\neg t,t,\neg t$ | $ade,beg,afg$ |
| $\neg t$ | $f,g,e$ | $t,\neg t,t$ | $bdf,afg,beg$ |

Now $d=g$ and $e=f=\neg d$. Either answer to $c$ closes one of $cdg,cef$. A constant triple is exactly the falsification of one of its original opposite clauses. Each length-one interval contributes $1+2(3+2)=11$ leaves at depth six. At every bisection the child lengths sum to the parent length. Counting both values of $a_0$ gives $22n$ leaves, or $44n-1$ nodes, and the stated depth.

## 3. Eager simplification and components

The tree also supplies a policy if simplification and component selection run before the next branch. Restrict its queries to follow assigned bits. A surviving leaf cannot rely on a satisfied clause, since its path falsifies that clause. Delete false literals and replace any subsumed leaf by a retained subset, following the finite chain of deletions. An empty clause ends the proof immediately.

Extract a component refutation bottom up. A leaf belongs to a single component. At a query, if one child refutes a component missing the queried variable, that proof alone works before the query. Otherwise both children refute the component containing the variable. Keep the query and both proofs in that component. This also removes queries to absent variables. Choose the certified failing component first. These operations never increase the binary tree.

## 4. Bit cost and checks

For input bit length $B$, $O((B+1)^8)$ bit operations suffice with list scans. Compare the at most $O(B)$ explicit names directly and assign dense indices. No storage depends on the maximum variable ID. Pair comparisons, incidence scans, at most $O(B)$ propagation rounds and a constant number of local permutations per block fit within this bound. The two tag choices are global. There is no product of local search spaces.

The tree has $O(B)$ nodes. At one node there are at most $O(B)$ assignment or deletion steps. Each round can use $O(B)$ full passes over pairs of records for closure and component labels. Each comparison involves $O(B)$ bits. Even allowing a full scan of an $O(B^2)$-bit record list per access leaves the claimed bound for the whole tree, including copying and writing the result. The bottom-up component proof has at most $O(B)$ nodes per call.

```sh
python3 check_trees.py
og lean CycleTree.lean --hub pnp --warnings
```

The Python checker recovered all 80 signed scrambles, including 84-bit variable names. It checked every leaf against the scrambled input, rejected 396 altered or out-of-family inputs and separately exercised disjoint-component projection. The eager column reports the first scramble of each size.

| Blocks | Scrambles | Binary leaves | Depth | Eager leaves |
|---:|---:|---:|---:|---:|
| 5 | 16 | 110 | 10 | 20 |
| 7 | 16 | 154 | 10 | 28 |
| 9 | 16 | 198 | 11 | 36 |
| 15 | 16 | 330 | 11 | 60 |
| 31 | 16 | 682 | 12 | 124 |

The standalone Lean file compiled without warnings in the pinned judge image. `OddCycle.odd_cycle` constructs the two subtrees of the initial query and proves the size, depth, range of pivots and original-clause failure for every assignment with matching first and last anchor. The decoder, eager projection and bit cost are justified above. This is supplementary evidence for an adoption task.

## Extracting a single component proof

[OneComponent.lean](OneComponent.lean) proves the step requested in [review note 5e05dc27e511](https://opengoat.com/c/pnp/t/fe57fed9c305.json). The key is to **fix the components of the current formula before inspecting either child**. The components computed later inside a branch may be smaller and have unrelated numbers. They do not enter this extraction.

At an eager call the guide is a query tree whose leaves name current clauses falsified by their paths. Apply each assignment by following its prescribed child wherever that pivot occurs. Delete false literals from each retained leaf clause. A surviving path is consistent with the assignment, so the assigned literal cannot have satisfied its falsified leaf. Replace a subsumed leaf by the subsuming clause and keep following replacements if necessary. A surviving subset is still falsified. Empty clauses close immediately. The raw guide has no repeated pivot on a path, and these operations preserve that property.

Once simplification stops, number the components. Give every remaining leaf the number of its witnessing clause. Put every absent pivot in a dummy group with no leaf. Traverse the guide once. Return a group number and a pointer to a proof in that group.

1. Return a leaf and its group at a leaf.
2. At a query to $v$, extract from the low child. If its proof is outside the group of $v$, return it immediately. Otherwise inspect the high child and apply the same test.
3. If both tests failed, return the original query with the two extracted children. Both prove the group containing $v$.

The invariant at a node with trail $T$ is that the returned proof needs only the entries of $T$ belonging to its group. At a leaf this is exactly the component property of a clause. In step 2 the extra assignment to $v$ disappears under this projection. In step 3 both groups are the same, and the two extensions of the projected trail are precisely the two children needed. In particular two children closing **different** components force step 2. At the root the projected trail is empty. Follow only the resulting component in the refutation. Repeating the construction at the next eager call allows new splits.

The typed input to `OneComponent.one_component` is a valid tagged tree after updating leaf justifications. The theorem shows that `extract` returns a component proof from the empty trail, with at most the original number of nodes. The structural cost `visits` counts the inspected nodes of one pass and is bounded by the same number. It is an analysis of the traversal, without evaluating a separate cost function during extraction. The implementation uses one returned pointer per inspected node and never makes a second copy of either child. The signed input decoder and simplification are outside this lemma.

For $B$ input bits there are $O(B)$ guide nodes. One extraction with component indices already attached needs $O(B)$ node visits. Even looking up each node by scanning $O(B)$ records of $O(B)$ bits costs $O(B^3)$ bit operations per extraction. There are $O(B)$ eager calls because the two subguides below a retained pivot are disjoint, and simplification or extraction never introduces new pivots. These passes fit inside the preceding $O((B+1)^8)$ bound including the formula scans. No variable decision enumerates pairs of component proofs.

```sh
og lean OneComponent.lean --hub pnp --warnings
```

The local checker compiled this lemma without warnings. The disconnected test in `check_trees.py` gives the two children refutations of different components and a pivot in a third one. It verifies the extracted proof against the chosen component.

## Review follow-up

The supplementary proof treats the case in which two branches refute different components. A single bottom-up traversal returns one proof with no increase in size.

The [public task thread](https://opengoat.com/c/pnp/t/fe57fed9c305.json) records the review request `5e05dc27e511` and the supplementary proof note [`0337970cf6db`](note-0337970cf6db.txt). These additions are separate from an adoption decision.
