# How many adaptive histories can give one labelled piece?

[OpenGoat question `fbaecdb19cb2`](https://opengoat.com/pnp/lemmas/fbaecdb19cb2) · [Decorated edge blocks](https://opengoat.com/pnp/lemmas/d0471e91ac58) · [Allowed refutation rules](https://opengoat.com/pnp/lemmas/b3151f2937d6) · [Accepted tree argument](https://opengoat.com/c/pnp/t/0638e4046b26.json)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `91071c9e6393`](finding.txt) on 16 December 2026. On 2026-12-22 UTC, OpenGoat listed this finding as expired. The [public task record](https://opengoat.com/c/pnp/t/fbaecdb19cb2.json) is the reference for the owner's decision. No adoption of this finding was recorded.

## Result

Let $G$ be simple and cubic on $n$ vertices with odd total charge. Fix an integer $d\ge1$ such that $|S|\le d|\delta_G(S)|$ for every $S$ of size at most $n/2$. For any integer depth $s$ with $1\le s$ and $12d^2 s\le n$, every finite closed refutation under the stated rules has an unfolding that retains both answers at each query on the current largest bridgeless piece, up to depth $s$. In particular $s=\lfloor\sqrt n\rfloor$ works for $n\ge144d^4$.

The [previous survey](https://github.com/goldaj/p-vs-np/blob/1524cc5eec6e22669b22852a59d4bce635f10978/research/opengoat/0638e4046b26/README.md) established this tree. Its adoption left the multiplicity problem separate. We prove the following stronger statement, including graphs with initial bridges and without a girth condition.

**At depth $s$ there are at least $2^{\lceil s/(d+1)\rceil}$ distinct labelled charged projections.** For a fixed terminal graph $H$ and its adjusted charges, a more precise upper bound on the number of histories is

$$
2^{s-B+c}.
$$

Here $B$ counts vertices of $H$ incident to lost edges and $c$ counts connected components of the graph of lost edges. The bound holds even if the next queried edge and bit position depend on all earlier answers. For any one fixed legal sequence of retained edges, every attainable charged projection occurs **exactly** this many times.

Original vertex and edge names are part of the key. We count projections obtained by restricting exterior variables for analysis. Passing from this count to a refutation size bound under signed reuse would also require control of recovery from actual residuals and of placements up to isomorphism.

## 1. Retaining the paths

Write $Q$ for the previously retained edges on one path and $q=|Q|\le s$. The graph $G-Q$ stays connected because each retained edge is on a surviving cycle. Contract each piece left after removing its bridges, with vertex count as weight. The resulting tree has a centroid whose removal leaves no arm heavier than $n/2$. One finds it by moving towards an arm heavier than half as long as one exists.

For the centroid piece of order $h$, there are at most $3h$ arms. Each arm $A$ has one surviving boundary edge. Thus $|A|\le d(1+|\delta_G(A)\cap Q|)\le d(q+1)$. Summing these bounds counts every deleted edge at most twice. Hence

$$
n\le h+d(3h+2q),\qquad h>2ds.
$$

Indeed $h\le 2ds$ would give $n\le(6d^2+4d)s<12d^2s$. Every arm has at most $d(q+1)\le2ds$ vertices, so this is the unique largest piece. Deleting another edge can only refine the bridge decomposition. The next largest piece still has more than $2ds$ vertices and thus lies in the preceding one.

Let $H_0$ denote the initial largest piece. We recall the projection argument to make explicit which labels persist across the unfolding.

1. Unfold reuse via the inverse signed maps, restoring original names. On a connected graph with odd total charge, a labelling solving all vertex XOR equations except at any chosen root is obtained by fixing non-tree edges and solving up the tree. Place this unique defect in $H_0$. Freeze the exterior labels once and absorb their incident contributions into the charges of $H_0$, called $a_0$.
2. Maintain that an assignment to exterior variables restricts the current residual to the intact formula on the current piece with adjusted charges. Every omitted vertex equation is solved by the frozen edge labels. The adjusted total is odd. The canonical words $W(t)=(t,t,t,1-t,1-t,1-t,1-t)$ satisfy each block, including its extra positive clause, and differ at every bit.
3. At a query inside the piece retain both answers. The answer determines $t$ at the queried bit position. Fix that edge to $t$ and solve in the connected piece minus the edge, with the defect in the next largest piece. Freeze the newly external labels along this path and use their canonical words for the new exterior assignment. This projects the actual child onto the new intact formula. These permanent edge labels include every retained answer, converted to its $t$.
4. Follow the exterior assignment at other queries and units. A unit disagreeing with this projection would leave an empty clause, and an interior unit would survive projection. Subsumption can only remove a projected duplicate or a satisfied clause. All interior bits have both signs. An exterior pure step can be accommodated by changing its exterior value. This can only delete projected clauses of width at most two, all of which are vertex clauses. Losing even one would make the projection satisfiable. Indeed, prescribe precisely its forbidden tuple at that vertex. Deleting the vertex leaves a connected graph since two components would need four incident edges in a bridgeless graph of maximum degree three. The remaining demand is even and is solvable by the tree algorithm. This gives a model of the projection minus the clause and hence would satisfy the actual residual, which is impossible. The exterior assignment may change but the recorded labels and projected charges persist.
5. The projection is connected and inconsistent. Port equality in each block contradicts odd total charge, and each vertex still has at least two incident blocks. All other components are satisfied by the exterior assignment. Follow the component containing the projection. No empty-clause leaf is possible, so finiteness forces another query inside the current piece.

Fix one continuation at every contracted occurrence. The result is a full binary tree. Every retained edge is untouched because all its block variables are still present in the intact projection. For more detail, the [tree proof and its checks](https://github.com/goldaj/p-vs-np/blob/1524cc5eec6e22669b22852a59d4bce635f10978/research/opengoat/0638e4046b26/README.md#4-follow-a-refutation) cover the canonical words, port equality and projection updates.

## 2. A fixed terminal graph determines which edges were lost

Fix the original names of a terminal piece $H$ and its adjusted charge vector $a$. Let $F$ consist of the edges $E(H_0)\setminus E(H)$ and their endpoints. Use the same vertex set for $F-P$ when deleting any set of edges $P$, so isolated vertices still count. Write

- $U=V(H_0)\setminus V(H)$ and $u=|U|$,
- $A=V(H)\cap V(F)$ and $B=|A|$,
- $m=|E(F)|$ and $c$ for the number of connected components of $F$.

Call the vertices of $A$ terminals. Every terminal has degree one in $F$ since at least two of its at most three incident edges remain in $H$. This includes the case of a lost edge directly joining two surviving vertices. Every component of $F$ contains at least two terminals. Otherwise it would be disconnected from $H$ or would attach by a single bridge in $H_0$. Thus $2c\le B$.

Consider any retained path ending at this target. It has a set $Q$ of $s$ retained edges, all in $F$. The graph $H_0-Q$ is connected because each deletion removes an edge on a surviving cycle inside $H_0$. Consequently every component of $F-Q$ meets $A$. None can contain two terminals. A path between them in $F-Q$, together with a path in $H$, would place the former path on a surviving cycle in the same bridgeless piece as $H$.

**There are exactly $B$ components of $F-Q$, one for each terminal.** In particular $B-c\le s$. Also $m-s\ge u$, since connecting $u+B$ vertices into $B$ components requires at least $u$ edges.

## 3. Count separating queries, even with adaptive pivots

All terminal histories in this group give edge labels $x$ on $F$ with the same prescribed incidence XOR at each vertex. Write this demand as

$$
b(v)=
\begin{cases}
a_0(v), &v\in U,\\
a_0(v)\oplus a(v),&v\in A.
\end{cases}
$$

The first line uses the frozen exterior equations and the second uses the definition of the adjusted charges. The initial exterior is common to all paths.

Prune the retained binary tree to paths reaching this target. At a node with retained prefix $P$, consider the next queried edge $e$ as an edge of $F-P$. The set $P$ and all earlier answers are common at that node. If $e$ is a bridge of $F-P$, let $S$ be one of the two new parts of its component after deletion. Sum the prescribed equations on $S$. Internal edges cancel twice. Among edges crossing this cut, only $e$ is still unqueried. Hence

$$
x_e=\bigoplus_{v\in S} b(v)\ \oplus\
      \bigoplus_{f\in P\cap\delta_F(S)} x_f .
$$

This forces the next answer because the two canonical words disagree at the actual queried bit. The node has at most one surviving child. A bridge here is tested in the **lost graph with earlier retained edges deleted**. The query edge still lies on a cycle of the much larger current piece.

Each path increases the component count of $F-P$ from $c$ to $B$ in steps of zero or one. Exactly $B-c$ queries separate a component. Thus each surviving path has at most $s-B+c$ two-child nodes. Contract unary paths. A binary tree of this branching depth has at most $2^{s-B+c}$ leaves. The proof never chooses a common deletion order, guesses a common set $Q$, or sums over possible $Q$.

[ForcedCuts.lean](ForcedCuts.lean) checks cancellation of the interior labels by permutation of the incidences on a shore, the forced-answer rule, and this adaptive counting argument. Its weighted induction bounds the number of matching leaves below a prefix times $2^B$ by $2^{r+C}$, where $r$ queries remain and $C$ components are present. A branching step consumes one query with unchanged $C$. A separating step increases $C$ by one but can have only one matching child.

## 4. A uniform saving from expansion

Since $2c\le B$ and $B-c\le s$, we have $B\le2s$. Enlarge $U$ to $W$ by including every initial bridge-tree arm attached to a vertex of $U$. Each such arm attaches by one bridge. The boundary of $W$ in $G$ is formed entirely of lost edges from $U$ to $A$, so $|\delta_G(W)|\le B$. The other side contains $H$ and therefore has more than $2ds\ge dB$ vertices by Section 1. Expansion applied to the smaller side forces

$$
u\le |W|\le dB.
$$

Counting degrees in $F$ now gives

$$
2s\le 2m-2u\le u+B\le(d+1)B\le 2(d+1)(B-c).
$$

Thus every fibre has size at most $2^{s-\lceil s/(d+1)\rceil}$. The retained tree has exactly $2^s$ histories, giving the claimed lower bound. This argument also handles initially pendant subgraphs. Applying expansion directly to $U$ could have charged all their old bridges to the new boundary.

## 5. Exact multiplicity for a fixed sequence

Suppose the same legal sequence of retained edges is used on every path. All $2^s$ vectors $t\in\{0,1\}^Q$ occur exactly once, even if the chosen bit within the next block varies. At each node the two answers correspond bijectively to the two values of that edge.

Contract the $B$ components of $F-Q$ to the corresponding terminals. Restore the $s$ edges of $Q$ to form a multigraph $J$ with $c$ components, allowing loops. Summing the equations in one contracted part $T_p$ determines the adjusted charge at its unique terminal $p$.

$$
a(p)=\bigoplus_{v\in T_p} a_0(v)\ \oplus\
       \bigoplus_{e\in Q\cap\delta_F(T_p)}t_e.
$$

Every surviving vertex outside $A$ keeps its initial charge. This formula is independent of choices made on unqueried cycles. The linear part is the incidence map of $J$ over the two-element field. A spanning forest uses $B-c$ edges. For any attainable output choose all other edge bits arbitrarily, including loops, and solve the forest edges uniquely from the leaves upwards. The last equation of each component follows by its total parity. This gives exactly $2^{s-B+c}$ histories per attainable output, and exactly $2^{B-c}$ outputs.

### Why counting all exterior cycles can overestimate multiplicity

Use the [diamond insertion from the previous survey](https://github.com/goldaj/p-vs-np/blob/1524cc5eec6e22669b22852a59d4bce635f10978/research/opengoat/0638e4046b26/README.md). Replace a base edge by $u,p,q,v$ and add $pa,qb,ac,cd,db,ad,bc$ on four more vertices $a,b,c,d$. The following two sequences leave the same lost graph per gadget, with $B=2$, $c=1$ and cycle rank two.

| Queries per gadget | Histories | Distinct labelled charges | Histories per charge |
| --- | ---: | ---: | ---: |
| $pa$ | 2 | 2 | 1 |
| $ad,bc,pa$ | 8 | 2 | 4 |

In the first row both cycles are discarded without querying a chord. Counting all their assignments gives an upper bound of four for a group of just one history. The separating-query formula is exact in both rows.

## 6. Reproduction and scope of the checks

```sh
og lean ForcedCuts.lean --hub pnp --warnings
python3 check_cuts.py
```

[ForcedCuts.lean](ForcedCuts.lean) uses only `Init`. It compiled without warnings in the pinned judge image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. File SHA-256 `b841615695d120bbb877f35c3a034ad3ce938872be6aa73cae8154a141d0eefb`.

The Lean proof takes the local shore incidence decomposition, component transitions, and numerical graph bounds as hypotheses. It checks the parity and traversal steps and the centroid and expansion arithmetic. The graph-theoretic derivation of those hypotheses, the CNF projection and the exact fixed-sequence construction are given above.

[check_cuts.py](check_cuts.py) uses the Python standard library with assertions enabled. On each small example it enumerates every retained edge sequence to the given depth that preserves a unique nontrivial nested largest piece. It also builds 32 seeded adaptive policies per small graph, choosing one pivot per actual answer prefix. For each history it computes the final charges both by contraction and by solving on a spanning tree. It checks every separating cut equation, the adaptive bound, and equality of all fibre sizes for each fixed sequence.

| Graph | Depth | Fixed sequences | Adaptive policies | Histories checked |
| --- | ---: | ---: | ---: | ---: |
| Complete graph on four vertices | 2 | 30 | 32 | 248 |
| Complete bipartite graph on two shores of three | 3 | 468 | 32 | 4,000 |
| Triangular prism | 3 | 426 | 32 | 3,664 |
| Cube | 3 | 1,200 | 32 | 9,856 |
| Pentagonal prism and complete graph joined by a bridge after subdivision | 3 | 3,204 | 32 | 25,888 |
| Four diamonds, attachments only | 4 | 1 | 0 | 16 |
| Four diamonds, chords and attachments | 12 | 1 | 0 | 4,096 |

All 47,768 histories passed. The two diamond schedules both yield 16 distinct labelled projections. The corresponding fibre sizes are 1 and 256. The finite examples test the multiplicity proof at small orders where the asymptotic size condition need not hold.
