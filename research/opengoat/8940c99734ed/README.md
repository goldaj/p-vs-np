# Why exchanging a chord with the rim preserves all completions

[OpenGoat audit 8940c99734ed](https://opengoat.com/pnp/lemmas/8940c99734ed) · [Discussion and review](https://opengoat.com/c/pnp/t/8940c99734ed.json) · [Adaptive chord question](https://opengoat.com/pnp/lemmas/51800ae46add)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `ab35d7f8d212`](finding.txt) on 17 December 2026. The [official decision](https://opengoat.com/c/pnp/t/8940c99734ed.json) records adoption of this finding on 17 December 2026 at 00:35:19 UTC. The task-specific account record confirms this exact finding as adopted. The separate public cited_finding field names the earlier example 69674357de15 instead. No point allocation is inferred here. The decision concerns the transfer of completions. The all-layer count and local checks are separate consequences.

**Every signed match preserves the set of completed cycle types, including between pins.** The exchange example in finding `69674357de15` shows why it is insufficient to say that a match must carry all rim edges to rim edges. The following argument addresses review `82bd173e5c50` for arbitrary $m\ge5$.

After a possible switch, both rims consist of the **same two paths of $m$ vertices**, with one traversal reversed. The unique unequal antipodal pair forces the charge word on one path to be a palindrome. This gives a bijection of completions preserving the final type.

## Recover the data from actual clauses

The cycle is on $2m$ vertices and an untouched chord joins opposite vertices. The only original nonzero charge is at 0. In each edge block the complementary ternaries are on $145,167,246,257,347,356$, with the additional positive clause on $124$. The vertex clauses forbid assignments of the wrong parity.

Joining paired ternary supports by intersection gives a seven-variable component for every intact block. A parity vertex has no such complementary ternaries, and restriction cannot create a new ternary. Within a full block, its two ports are the two variables of paired incidence two in the unpaired decoration. Each matched pair of monochromatic ternaries makes the sign flips agree across its support. Connectivity makes them constant on a block, and the decoration fixes them to zero in the original conventions.

Group the clauses that meet at least two intact blocks by support. These are precisely the vertex groups. Intact blocks connect their two endpoint groups, giving the graph $G$ of the rim and the $r$ untouched chords. At every vertex the two rim ports survive, so no unit or subsumption can erase a vertex constraint. Any separated private parts of completed equal chords are irrelevant to this graph.

Between pins exactly one crossing ternary support contains an outside variable. That variable is the pending port. Among clauses avoiding the intact blocks, take just the component containing it. For port 1 pinned to 0 this component has three binary clauses, on $45,67,24$. For port 1 pinned to 1 it has two, on $45,67$. Subsuming the positive $246$ by $24$ affects only the ternaries. Exchange $(1\,2)(5\,6)$ for the other pin order. No unit or pure step arises in either variant. Thus the original pin bit equals three minus the binary count.

The pending port is forced to that bit. A two-two split on $4,\ldots,7$ makes one matching demand opposite values of the same bit. Otherwise all three matchings force $1,2,3$ opposite the majority. Equal pins $t$ extend with bit 3 equal to $t$ and bits 4 through 7 equal to $1-t$. A signed match of the private components maps their nonempty solution sets bijectively and must take the forced literal of the pending variable to the forced literal at the other end of the map. Substituting it in the crossing support for purposes of comparison gives the same adjusted charge under the match, even with arbitrary external sign conventions.

Read all other charges in the intact conventions. We now have a charge bit on every vertex. Degree three means a free endpoint of an untouched chord. Degree two means its chord value is fixed, including a pending forced value. The marks and adjusted bits are intrinsic. This is a comparison of the formulas and introduces no new proof move.

## Classify all possible rims in G

Transport one rim to the other formula by the match, keeping both decompositions of the *same* graph. With no untouched chord the rim is already the entire graph. For one chord, the paths between the two trivalent vertices have lengths $1,m,m$, so the chord is distinguished by length.

For $r\ge2$ suppress each path with internal vertices of degree two, remembering its edge length. The remaining rim has $2r$ trivalent vertices, with the second half in antipodal order. Its cyclic lengths repeat after $r$ steps and sum to $2m$. Each chord has length one.

- **At least four untouched chords.** Recenter the compressed graph at any vertex 0. Only its chord neighbour $r$ shares a second common neighbour with each of $1,2r-1$, via $r+1,r-1$ respectively. The two rim neighbours have only 0 in common. Equivalently a chord lies on two squares and a rim edge on one. This identifies all chords and hence the expanded rim.
- **Two.** The compressed graph is $K_4$. If the perfect matching of chords changes, the two new chords must be opposite unit edges of the old rim. Removing these edges from that rim leaves two paths of length $m-1$ each.
- **Three.** The compressed graph is $K_{3,3}$. If the new chord matching avoids the old one entirely, it is an alternating perfect matching on the old six-cycle. It takes one of each pair of opposite rim edges. All those lengths would be one, forcing $m=3$. Two common matching edges force the third. In the only remaining case there is one common chord. Label it $03$ on the old compressed rim $012345$. The remaining four vertices $1,2,4,5$ must use $12$ and $45$ as new chords. Again these are opposite unit edges of the old rim.

Thus in either switching case, deleting the two exchanged rim edges leaves two common paths $P,Q$ of $m-1$ edges each. Joining the opposite ends of the paths with one of the two matchings gives traversals $P,Q$ or $P,\operatorname{rev}Q$ after choosing the starting end and direction. In particular corresponding path positions are antipodes. This argument includes unequal internal edge lengths.

## Transport all completions

Use $P,Q$ also for the adjusted charge words in the first traversal. Write $R$ for reversal, and $e_i$ for a word with just bit $i$ set. The free positions are precisely the trivalent vertices. Their masks agree on $P,Q$ since they are antipodes in the first rim. They also agree on $P,RQ$ by the second rim. Thus the common free mask is palindromic.

In each decomposition the original charge creates one unequal antipodal pair. Each already pinned chord toggles its two ends equally, including the forced pending end. The same holds for any choice of remaining toggles. In particular **before** choosing the free bits there are indices $i,j$ such that

$$
P\oplus Q=e_i,\qquad P\oplus RQ=e_j.
$$

If $i=j$ then $Q=RQ$. Otherwise $Q\oplus RQ=e_i\oplus e_j$ is reversal-invariant, so $R$ exchanges $i,j$ because reversal has at most one fixed position. Equivalently, bit $i$ changes between $Q$ and $RQ$ and therefore so does its distinct mirror. Reversing the first equation now gives $RP\oplus RQ=e_j$, hence $P=RP$.

Let $z$ range over words supported on the free mask. The two completion families, before taking dihedral types, are

$$
(P\oplus z,\ Q\oplus z),\qquad (P\oplus z,\ RQ\oplus z).
$$

If $Q$ is palindromic, take the same $z$. If $P$ is palindromic, take $Rz$ in the second family. The resulting two half-words are simultaneous reversals of the first pair, realized by a cycle reflection and a half-turn. The mask is invariant and each correspondence is its own inverse. This proves equality in both directions. The pending forced bit is already included, so it is never varied. As in [the full-word classification](https://opengoat.com/pnp/lemmas/03770d4042df), a reflection lifts through intact blocks by reversing ports with $(1\,2)(5\,6)$.

## Consequence for adaptive traces

The [earlier count with four chords left](https://github.com/goldaj/p-vs-np/blob/6d73a4357470a3f4f5c211a63e686bc76faec716/research/opengoat/51800ae46add/README.md) can now include every layer. With $i$ chords started, one class covers at most $2^{m-i}$ completion types. Each type represents at most four full words because the image of 0 lies in the unique exceptional pair and there are two possible directions. At a first pin, the two children together cover the parent types. At an equal second pin, the types are unchanged. Reuse transports all types even if it exchanges rim edges and chords. Thus at each layer at least $2^i/4$ classes are needed to cover the root words.

Intact block count distinguishes the values of $i$, and the pending port distinguishes the phases. Count the root once and each $i=1,\ldots,m$ twice, once in each phase. Four times the total number of classes is at least $1+2\sum_{i=1}^m2^i=4\cdot2^m-3$. Hence **at least $2^m$ distinct residual classes** are visited by the chord strategy. This includes the entry to the final rim-only phase. It assumes the rim blocks stay intact until every chord has been processed.

## Checks and scope

- [Exchange.lean](Exchange.lean) proves the palindrome alternative for an arbitrary involution and the two-way transport for every test invariant under simultaneous reversal.
- [AllLayers.lean](AllLayers.lean) extends the previous standalone counting file. It checks the square test, the four-word bound, the cover induction under reuse and the sum to $m$. The classification of the small graphs, recovery from clauses and the application of the coverage premises are proved in prose above.
- [check_exchange.py](check_exchange.py) tests both pin orders with and without subsumption. It enumerates all positive ordered gap vectors for $5\le m\le13$ and $2\le r\le\min(6,m)$. There are 18 alternative rims at $r=2$, 15 at $r=3$ and none at larger tested ranks. It also checks 13,264 compatible pairs of path words with free masks and 74,528 individual toggle choices. This finite check allows arbitrary initial charge patterns satisfying the two one-mismatch equations.

Both standalone files passed the local Lean check without warnings. The audit is evaluated by adoption.

```sh
python check_exchange.py
og lean Exchange.lean --hub pnp --warnings
og lean AllLayers.lean --hub pnp --warnings
```
