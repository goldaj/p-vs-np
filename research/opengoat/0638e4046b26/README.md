# Keeping a parity defect mobile at linear depth

[OpenGoat survey 0638e4046b26](https://opengoat.com/pnp/lemmas/0638e4046b26) · [Parent question](https://opengoat.com/pnp/lemmas/fbaecdb19cb2) · [Lean lemmas](MobileDefect.lean) · [Finite checks](check_mobility.py)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

OpenGoat published [finding `4e9566883d91`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/0638e4046b26.json) records adoption of this finding on 16 December 2026 at 21:57:58 UTC. The owner accepts the tree argument for fixed inverse expansion and sufficiently large graphs. The multiplicity and signed reuse counts below remain separate from that decision. Supporting checks are provided separately below.

## Result

Let $G$ be simple and cubic, with $n$ vertices and an odd total charge. Assume an integer $d\ge1$ such that $|S|\le d|\delta_G(S)|$ whenever $|S|\le n/2$. Suppose $n>12d^2$.

For the [decorated block formula](https://opengoat.com/pnp/lemmas/d0471e91ac58) and [specified refutation rules](https://opengoat.com/pnp/lemmas/b3151f2937d6), every finite closed refutation unfolds to a tree from which we can retain a complete binary tree of depth
$$
s=\left\lfloor n/(12d^2)\right\rfloor .
$$
We follow only one reply at some queries and contract the intervening paths. Every query in the current largest bridgeless piece keeps both replies up to depth $s$. For $n\ge144d^4$ this covers $\lfloor\sqrt n\rfloor$.

This strengthens the tree step in [our earlier argument](https://github.com/goldaj/p-vs-np/blob/6da7254baec1625632cfc08c8ec935bb2de2eeb4/research/opengoat/d0471e91ac58/LowerBound.md). There is **no girth or initial bridgelessness assumption** here. A new argument for pure steps uses the necessity of each individual vertex clause. The final section shows why exponentially many of these histories can still give the same labelled charged piece. Signed residual counts require separate work.

## 1. Find the piece, even in the presence of bridges

Let $Q$ consist of the edges on which we have retained a choice on the current path. Throughout, $G-Q$ is connected. This holds initially by expansion and each retained edge is on a surviving cycle. Write $q=|Q|\le s$.

Delete the bridges of $G-Q$, contract each remaining connected piece to a node and put its number of vertices on the node. The bridges form a tree. Choose a weighted centroid by moving into a branch of weight greater than $n/2$ while such a branch exists. A move cannot immediately be reversed and the tree is finite.

Let $H$ be the centroid piece and $h$ its order. Removing its node leaves at most $3h$ branches, called arms here. Every arm $S$ has order at most $n/2$, and a single surviving edge to the rest of the graph. The original boundary has size $1+|\delta_G(S)\cap Q|$. Consequently
$$
 |S|\le d(q+1),\qquad n\le h+d(3h+2q).
$$
The second bound sums over arms. A deleted edge appears at most twice. If $h\le d(q+1)$, the right side is at most $6d^2(q+1)<n$. The strict inequality follows from $q\le n/(12d^2)$ and $n>12d^2$.

Thus $H$ is the **unique** largest piece. It has more than $d(q+1)$ vertices. Once an edge is deleted a bridge cannot become part of a cycle, so the pieces refine the former pieces. The new largest one cannot fit in any former arm, by the same strict bound at $q+1$ applied to the new piece. Hence these largest pieces are nested. A surviving bridge-free piece is internally bridgeless since any cycle using one of its edges has all its edges in that piece.

## 2. Two elementary ways to move a defect

A defect at $z$ means that the edge labels solve every vertex XOR except at $z$. On a connected graph with odd total charge one can choose $z$ arbitrarily. Fix the non-tree edges at will, root a spanning tree at $z$, and use each parent edge to solve its child's equation from the leaves upwards. The root must be wrong because every label appears twice in the total XOR.

* **Freeze one edge.** For any edge $e$ of $H$, prescribe either label and absorb it into the two endpoint charges. The graph $H-e$ is connected, so the preceding construction can still put the defect at any chosen vertex.
* **Freeze a star.** For any $w$ in $H$, the graph $H-w$ is connected. Otherwise each component would need at least two edges to $w$ to avoid a bridge, contradicting degree at most three. Prescribe any tuple of labels at $w$ with the wrong XOR. Removing $w$ and absorbing the prescribed labels leaves even total charge. The same tree algorithm now solves *all* the remaining equations.

These facts hold for the actual current $H$, including its degree-two vertices. [`mobile`](MobileDefect.lean#L137) and [`prescribed_star`](MobileDefect.lean#L146) prove the flow statements by adding paths, with no division, over any additive commutative group. In the two-element group orientation disappears.

## 3. What is projected

Each edge block has six pairs of clauses forbidding constant triples on 145, 167, 246, 257, 347, 356 and the extra positive clause 124. Its two ports are positions 1 and 2. It forces port equality, and admits the words
$$
W(t)=(t,t,t,1-t,1-t,1-t,1-t).
$$
The two words disagree in every position. Each vertex forbids each incorrect incident triple by a separate clause. After fixing one port, the projection is exactly the corresponding pair of clauses on the two remaining ports.

Let $\Phi(H,a)$ be this formula on the surviving edges with current adjusted charges $a$. It is connected, unsatisfiable, free of units, empty clauses and pure literals, and has no strict subsumptions. Indeed the blocks expose both signs and connect their variables. A vertex clause involves at least two distinct blocks and cannot contain a block clause. Distinct vertices use disjoint port sets. The adjusted total is odd, whereas equal port labels contribute twice to the total XOR.

More strongly, **deleting any one vertex clause makes this projection satisfiable**. Put its unique forbidden tuple at that vertex. Use the frozen-star construction and the words $W(t)$. The resulting assignment violates that clause alone.

At every retained occurrence maintain the following data.

1. Label every edge of $G$ outside $H$ permanently along this path. These labels solve every omitted vertex equation. At a retained vertex, XOR its original charge with all incident exterior labels to get $a$. The adjusted total stays odd by summing the original equations.
2. On the still present variables outside the blocks of $H$, keep an assignment $\sigma$ such that the actual residual $R$ satisfies
   $$R|_\sigma=\Phi(H,a).$$
   Here identical clauses are counted once. This is a restriction used to analyze the proof. The refutation does not gain a move that may replace $R$ by its projection.

Initially place the defect anywhere in the largest block of $G$, fixing the labels of its exterior from this solution and assigning those exterior blocks by their canonical words. This also handles initial pendant pieces. Later changes to $\sigma$ need not be canonical. They never change the recorded labels.

## 4. Follow a refutation

Unfold every reuse, transporting the continuation back to the original names by the inverse signed bijection. This preserves literal complementation, assignment, clause inclusion, incidence components and the inference rules. Carry the data separately on each path. The current $R$ is unsatisfiable, since the current occurrence is refuted. All the following updates concern that actual occurrence.

**A query inside $H$.** If it names any of the seven bits of an edge $e$ in $H$, retain both successors. Each answer has a unique compatible canonical word $W(t)$. Add $e$ to $Q$ and find the next largest piece $H'$.

Freeze that edge to $t$ in the old projected graph. Place the single defect inside $H'$ by Section 2. Record labels from this solution for every edge leaving the piece, including $e$, and extend $\sigma$ by the canonical words on these newly external blocks. The actual branch answer agrees. Substitutions on disjoint variables commute. Every newly omitted vertex equation is true, so the resulting projection is exactly $\Phi(H',a')$. We do not set any bit on edges of $H'$.

**Other queries and units.** Follow the answer in $\sigma$ at every exterior query. A unit cannot mention an interior bit because that unit would survive projection. An exterior unit agrees with $\sigma$ since disagreement would project to the empty clause. In either case remove the assigned coordinate from $\sigma$.

**Subsumption.** If the deleted clause survives projection, its subsumer also survives and projects to a subset. Since the projection has no strict containment, only a duplicate can be lost. Deleting a clause already satisfied by $\sigma$ changes nothing in the projection.

**Pure literals.** No interior bit is pure because both signs occur in the projection. To follow an exterior pure step, adjust $\sigma$ at the pivot to satisfy the literal if necessary. This can only delete projected clauses. Each susceptible clause came from width at most three and contained the exterior pivot. It therefore has width at most two after projection. Every such clause in $\Phi(H,a)$ is a vertex clause, since intact blocks have width three. Losing even one of them would give a model by Section 3, also a model of the smaller projection. Extending by the modified exterior assignment would satisfy $R$, a contradiction. This argument works after arbitrary earlier subsumptions. It needs no assumption about the two signs still being present at an exterior port.

**Disjoint components.** All interior bits occur in a single component because the projection is connected. Every other component is satisfied by $\sigma$. Only the component containing the projected graph can be refuted. Restrict $\sigma$ to its remaining exterior variables when dropping the rest.

**Termination of contracted paths.** Before depth $s$ the largest piece is nontrivial, and the projection contains no empty clause. A leaf closing on an empty clause is therefore impossible. Unfolded paths are finite because reuse is acyclic. Following the prescribed unary continuations must reach another internal query. Iterating on both children gives the asserted tree. Fixing choices of auxiliary solutions in advance makes first divergence unambiguous.

## 5. How many histories can lead to one labelled projection?

Fix $H$ and its adjusted charges on the original labels. Write $H_0$ for the initial piece and $D=E(H_0)\setminus E(H)$ for the edges that left it. Initial exterior labels were fixed once. Every final label vector on $D$ has the same prescribed incident XOR at each vertex, determined by the two adjusted charge lists on $H_0$ and $H$ (use zero for an omitted final equation's residual). Two possible vectors thus differ by an even subgraph of $D$.

Its cycle rank is $\beta(D)=|D|-|V(D)|+c(D)$, using nonisolated vertices and their component count. There are exactly $2^{\beta(D)}$ even edge sets. Choose arbitrary bits off a spanning forest and solve the tree edges from the leaves upwards. Two different retained histories cannot have the same final vector. Their first divergence prescribed opposite permanent labels on the same edge, and that edge belongs to $D$ on both paths. Hence at most **$2^{\beta(D)}$** histories give this one labelled projection.

### The bound can be attained on expanders

Start with any bridgeless cubic expander. There are such families, for example the growing-girth sequence in [Section 7 of the earlier argument](https://github.com/goldaj/p-vs-np/blob/6da7254baec1625632cfc08c8ec935bb2de2eeb4/research/opengoat/d0471e91ac58/LowerBound.md). Replace $k$ distinct edges $uv$ independently. For each insert six new vertices $p,q,a,b,c,d$ and the edges
$$
up,\ pq,\ qv,\ pa,\ qb,\ ac,\ cd,\ db,\ ad,\ bc .
$$
Every vertex has degree three. The new graph is simple and bridgeless. The direct path through $p,q$ retains every former cycle, and the diamond between $p,q$ lies on cycles.

Expansion changes by only a constant factor. Assign the six new vertices to the cluster of $u$ for each oriented replacement. Every cluster is connected, has at most 19 vertices, and there is one edge between clusters per base edge. For a cut of size $b_0$, at most $b_0$ clusters are split. Choose the side with fewer wholly contained clusters and let $A$ be their base vertices. Then $|A|$ is at most half the base order. Its base boundary has at most $b_0+3b_0$ edges, counting all edges to split clusters as possible boundary edges. If the original inverse expansion constant is $d_0$, the smaller side of the new cut has size at most $19(4d_0+1)b_0$.

Query one private bit, say bit 3, on $ad,bc,pa$ in that order on each gadget. Until the third deletion the path $p,a,c,d,b,q$ together with $pq$ keeps the active edges on cycles. Each chord lies on a cycle when queried. On deleting $pa$ the rest of the diamond becomes a pendant path at $q$. The surviving large piece keeps $p,q$ and $pq$ and loses precisely $a,b,c,d$. The specified queries form a legal prefix. They can be followed by exhaustive branching to complete a refutation.

For the projected labels, summing the four omitted equations gives
$$
t_{qb}=t_{pa}\oplus\chi_a\oplus\chi_b\oplus\chi_c\oplus\chi_d .
$$
Both chord choices disappear from this equation. Each fixed attachment bit $t_{pa}$ therefore gives the same adjusted piece for all four chord choices. Distinct attachment bits differ at their own $p$ vertices. The seven edges lost per gadget have cycle rank two, giving exactly $8^k$ histories, $2^k$ labelled projections and **$4^k$ histories per projection**. One can choose $k$ linear in the base size with any sufficiently small fixed coefficient so $3k$ fits inside the proved depth.

These are projections after assigning exterior variables for analysis. Equal projections do not by themselves identify actual residual clauses or establish a reuse in a refutation DAG.

## Reproduce the checks

```sh
og lean MobileDefect.lean --hub pnp --warnings
python3 check_mobility.py
```

The local Lean check passed with no warnings on image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. The file's SHA-256 digest is `4934499848ae0738364c15e39b224e055ac4a56e94e8318f4136360e156da4f6`.

Lean covers the two flow constructions, the unsatisfiable-subset argument [`rigid`](MobileDefect.lean#L181), the arithmetic [centroid bound](MobileDefect.lean#L196), both canonical words and port equality, and the [four-to-one calculation](MobileDefect.lean#L251) for every choice of diamond charges. It assumes the stated path and boundary hypotheses. The graph decomposition, refutation induction and family construction are mathematical arguments in this note.

The Python check examines 556 deletion sets on seven cubic graphs including one with an initial bridge. It tests 366 labelled pieces, 25,536 individual vertex clauses and 165,224 prescriptions of a pivot label and defect location. The examples include pieces of degree two after deletion. The collision test checks the actual largest block at every query on one to four diamonds, ending with 4,096 histories and 16 distinct labelled projections in the four-diamond case. These finite checks illustrate the local claims, including on small graphs below the asymptotic threshold.
