# An explicit 3-CNF lower bound with signed residual reuse

[OpenGoat question b3151f2937d6](https://opengoat.com/pnp/lemmas/b3151f2937d6) · [Task record](https://opengoat.com/c/pnp/t/b3151f2937d6.json) · [DIMACS generator](indexed.py) · [Finite tests](check_indexed.py)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

OpenGoat published [finding `278ac7ee40b6`](finding.txt) on 16 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/b3151f2937d6.json) on 2026-12-22 UTC. The explicit unsatisfiable formulas have size $O(t^2 \log^2 t)$ bits. Even with free signed variable maps, the allowed simplifications, component splits and adaptive branches generate at least $2^{\lfloor(t-1)/2\rfloor}$ distinct branch classes. The bound applies to this rule set.

## Result

**No.** For every integer $t\ge3$ we construct an unsatisfiable formula of bit length $L=O(t^2\log^2 t)$, with three distinct variables in each clause, requiring at least

$$
2^{\lfloor(t-1)/2\rfloor}
$$

distinct branching residuals up to signed variable permutations and clause reordering. The lower bound is $2^{\Omega(\sqrt L/\log L)}$. It holds for every adaptive choice of variables and even with free isomorphism tests. Thus no polynomial clock can always produce the required explicit refutation DAG. Unsatisfiable inputs suffice since the other allowed output is a model.

The rules used here are unit propagation, assignment of a pure literal to its satisfying value, subsumption, splitting on disjoint variable components, branching on any free variable, empty-clause closure and reuse of a refuted residual by a signed isomorphism. A branch requires both children. At a component split one refuted component suffices. Subsumption means deletion of a clause containing another clause. This answer concerns those rules only. It leaves unrestricted SAT algorithms and P versus NP open. In particular, even if a general polynomial decision procedure were available, the rules would still require an explicit closed DAG here.

The proof has two parts. **Identify what a cache entry preserves** by making each intact edge recognizable in the actual clause set and recovering its boundary data from the exterior. **Count how much of the search can reach one entry** by keeping all label extensions when a piece falls off. Those extensions can collide, even in large groups. The cycle rank of the omitted graph bounds that multiplicity.

## 1. Graph and clauses

Let $G$ be a simple connected bridgeless cubic graph with $n$ vertices and $M$ edges. Write

$$
B=\min_{n/4\le |S|\le3n/4} |\delta_G(S)|,
\qquad r(H)=|E(H)|-|V(H)|+1
$$

for the balanced cut parameter of $G$ and the cycle rank of a connected graph $H$. We will prove the bound $2^{\lfloor(B-1)/2\rfloor}$. Section 7 gives the explicit graphs with $B\ge t$.

Choose distinct indices $0,\ldots,M-1$ for the edges and order the two ends of each edge. Put $\ell=\lceil\log_2 M\rceil$ and $m=2+2\ell$. Give each edge a separate block $x_0,\ldots,x_m$ with ports $x_1$ and $x_m$ at its two ends. All subscripts in the next list are local to the block.

* For each $1\le i<m$, put six clauses on $x_0,x_i,x_{i+1}$. Each clause forbids one of the six nonconstant triples.
* Add $x_0\vee x_1\vee\neg x_m$.
* For every bit $\epsilon_j$ of the edge index, $0\le j<\ell$, add $x_1\vee x_{2+2j+\epsilon_j}\vee\neg x_m$.

The six-clause supports form a fan. They enforce a constant word on the whole block. Both constant words satisfy all the extra clauses. There is **one extra support per digit**, regardless of the index. This fixed count matters when clauses can disappear.

Pick vertex charges $\chi_v$ of odd total parity. At each vertex require the XOR of its three ports to equal $\chi_v$, by forbidding the four wrong triples. Summing these equations modulo two gives a contradiction since each edge contributes twice. There are $(m+1)M$ variables and $(6(m-1)+1+\ell)M+4n$ clauses. The construction uses no unit clauses, fixed variable names supplied to the solver, or external colours.

## 2. A full block determines its original edge

Unfold the refutation DAG. At each reuse, pull the continuation back along its signed isomorphism. This gives original coordinates at every occurrence. Fix all proof choices and all reuse maps. Every remaining clause is a restriction of an original clause. In particular **every surviving ternary clause is original** in these coordinates. We count distinct clauses, so allowing removal of duplicate copies makes no difference.

Consider any signed isomorphism between two such actual residuals. If a block retains all its internal clauses on one side, then its entire image on the other side is the same indexed block, coordinate by coordinate and sign by sign.

1. Six distinct ternary clauses on one support must come from a fan triple. Vertex supports originally have four clauses each and extra supports have one. On the source block all $m-1$ sixfold supports meet at the hub. Their images therefore belong to one target block. They exhaust its $m-1$ fan triples and use all its variables.
2. The $\ell+1$ extra triples map to distinct internal ternary supports other than these fan triples. A vertex clause uses three different blocks. Thus all the possible extra supports in the target block are present and used. This step rules out a larger tag being trimmed to impersonate a smaller one.
3. The all-zero word maps to a model of the target fan, so either every sign is flipped or none is. A simultaneous flip takes a clause with two positive literals to one with only one positive literal. All extra clauses have two positive literals. Hence no sign flips.
4. The common hub is fixed. Removing it from the fan supports leaves the path $1,\ldots,m$. The unique extra support containing the hub distinguishes the positive end $1$ from the negative end $m$. That fixes the entire path. The other extra supports now read out the index bit by bit, proving the claim.

This argument applies before any simplification of the exterior and with arbitrary damage to other blocks. We do not assume the solver propagates equality through a partially assigned block.

## 3. Track a connected contradiction

For a connected bridgeless piece $H$ with more than $n/2$ vertices, let $\Phi(H,a)$ consist of its intact original edge blocks and the port equations of charges $a$ on its remaining incidences. Use the same forbidden-tuple encoding, with two binary clauses at a degree-two vertex. The minimum degree is two. Let $b(H)$ be the number of degree-two vertices, also the number of missing incidences of $H$ in $G$.

For odd total $a$, this formula is unsatisfiable and connected. There are no empty clauses, units, pure literals or strict containments. Each variable occurs with both signs in its fan. Binary vertex supports use two different blocks and cannot be contained in any fan clause or in a different vertex support, since each port belongs to just one vertex.

**Every vertex clause is essential.** For a vertex $v$, the graph $H-v$ is connected. Otherwise each component would need at least two edges to $v$ by bridgelessness, exceeding degree three. Prescribe the wrong tuple forbidden by the particular clause at $v$. Absorb these fixed edge values into the other equations. Their new total is even, since we changed the required parity at exactly one vertex. Assign the non-tree edges arbitrarily in a spanning tree solution on $H-v$, solve leaf to root for the tree edges and use even total at the root. The resulting constant edge words satisfy every clause except the specified one.

At a tracked occurrence with actual residual $R$ maintain the following data.

* $Q$ is the set of edges queried while retained. The graph $G-Q$ is connected and $H$ is its unique piece on more than $n/2$ vertices after removing all bridges.
* Every edge of $D=E(G)\setminus E(H)$ has a permanent bit label. These labels satisfy the original equations at all vertices outside $H$. At each vertex in $H$, XOR the labels of omitted incidences into $\chi$ to obtain $a$. The total of $a$ is odd, by summing the omitted equations.
* An assignment $\sigma$ of the remaining exterior variables gives **exactly** $R|_\sigma=\Phi(H,a)$ after duplicate removal. All coordinates in $H$ are untouched. For every edge of $Q$ the answer to its retained query equals its permanent label.

Initially $Q$ and $D$ are empty, $H=G$ and $a=\chi$. The auxiliary restriction $\sigma$ is only for the analysis. It is never a proof rule or a cache key.

### Moving to the next retained query

Follow an exterior branch by its value in $\sigma$, completing any irrelevant variables deterministically. A unit must be exterior and agree with $\sigma$, since otherwise a unit or empty clause would survive. For subsumption, if the larger clause survives projection, the smaller one survives and projects to a subclause. By the absence of strict containments they give the same projected clause.

A pure variable is exterior. If necessary change its value in $\sigma$ to satisfy the pure literal. This can only erase projected clauses. Each possibly lost clause has width at most two because an exterior literal was present in the original residual clause. So the only possible loss of a distinct clause is a binary vertex clause. By essentiality, losing even one would give a model of the projection and hence of $R$. Every residual on this refutation path is unsatisfiable by soundness. Thus the projection stays exact. This reasoning allows $\sigma$ to change on partial blocks. The permanent labels are kept separately.

At a component split all the retained variables occur in one component by connectivity of the projection. Every other component is satisfied by $\sigma$. Save such a model for each discarded component. The refuted component must contain the retained formula. Reuse transports the continuation as in Section 2.

These steps cannot end at an empty clause because the projection has none. The unfolded proof is finite, so a query of a retained bit must occur. **Look at the actual residual immediately before that query.** Stop this occurrence there if $b(H)+2\ge B$. Otherwise follow Section 4. Using actual branch nodes also accommodates implementations that store entire simplification trails on arcs.

## 4. A retained query and all its extensions

Suppose $b(H)+2<B$ and the query is on a bit of edge $e$ in $H$. Put $e$ into $Q$. Deleting $e$ keeps $H$ connected, hence keeps $G-Q$ connected. Each bridge of $H-e$ must separate the endpoints of $e$, or it would have been a bridge of $H$. Thus the pieces of $H-e$ after bridge removal, including isolated vertices, form a path when contracted.

**A strict majority piece survives.** Otherwise take the first prefix of this path with at least $n/4$ vertices. It has at most $3n/4$ since each piece has at most $n/2$. Its original cut has at most $b(H)+2$ edges, counting the missing incidences of $H$, edge $e$ and at most one path bridge. This contradicts the definition of $B$. Let $H'$ be the surviving majority piece. It is also the majority piece in the new $G-Q$. Previously separated pieces cannot merge upon deleting another edge, and every cycle of the old $G-Q$ meeting an edge of $H$ lay in $H$.

Write

$$
W=V(H)\setminus V(H'),\quad F=E(H)\setminus E(H'),\quad
k=|F|-|W|=r(H)-r(H').
$$

**There are exactly $2^k$ label choices** on $F$ satisfying the adjusted equations at all vertices of $W$. Contract $H'$ to a root and choose a spanning tree using $H-e$. Its $|W|$ edges are pivots. Assign every other edge of $F$ freely, including $e$ and any loops at the root. Solve each nonroot equation for its parent edge from the leaves upwards. This gives existence and uniqueness for each free vector. In particular $k\ge1$ and both answers to the actual query occur.

For each choice follow the corresponding child of the proof and extend $\sigma$ on every still free bit of $F$ by its constant word. The queried bit has the selected value. Whole omitted blocks are satisfied, equations at $W$ disappear and all other equations restrict to the new charges on $H'$. This gives the invariant again. The same proof child can occur several times with different auxiliary data. No extra branching is required of the solver.

Give each occurrence weight $2^{r(H)}$. The $2^k$ new occurrences of weight $2^{r(H')}$ preserve the sum. All nonretained steps follow just one continuation. The rank strictly drops at each retained step, so every path stops. With $g=r(G)$, the total weight of the stopped occurrences is exactly $2^g$.

## 5. What a signed residual class remembers

Consider any two stopped occurrences with isomorphic **actual** residuals. Their auxiliary restrictions need not be images of one another.

**The same named piece survives.** Every edge block of $H_1$ is intact, as all its original ternary clauses occur in the projection. Section 2 fixes each of these blocks in the second residual. No edge in $Q_2$ can have a full block, since a bit has been queried. Thus $H_1$ is a connected bridgeless subgraph of $G-Q_2$ with more than $n/2$ vertices. It lies inside $H_2$, since a bridge cannot belong to a cycle. The inverse map gives the reverse inclusion. Write $H$ for the common piece. Every retained bit and its sign are fixed.

**The charges can be recovered without knowing $\sigma$.** For one history let $R_0$ be the subformula of $R$ containing all clauses disjoint from the final retained variables. It has a model, namely the exterior restriction in the invariant. Take any model of $R_0$, completed on all current exterior variables. We claim its surviving boundary ports are forced.

First lift this model backwards through the history, requiring only clauses disjoint from the final retained variables at each earlier point.

* Restore fixed variables at their recorded values. Each earlier exterior clause was either satisfied by the assignment or restricted to an exterior clause. This covers branch, unit and pure steps.
* At a deletion by subsumption, a subclause of an exterior clause is itself exterior. Restore duplicates in the same way.
* At a split, restore the saved models of discarded components on their disjoint variables. Undo any signed coordinate changes.

This produces values solving all original block constraints on $D$ and all vertex equations outside $H$. It places no requirement on vertices meeting $H$. In particular the entire word of each edge in $Q$ is forced by its recorded query. Thus the lifted values on $Q$ agree with its permanent labels. We make no uniqueness claim for labels on cycles in the discarded pieces.

Now let $f$ be an omitted edge incident to $H$ with $f\notin Q$. It is a bridge of $G-Q$, since otherwise it would be in the same piece as $H$. Take the shore of this bridge disjoint from $H$. Summing its vertex equations determines $f$, because all the other edges of the original cut belong to $Q$. This also agrees with the permanent labels. Therefore **every current variable in an exterior block incident to $H$ has the same value in every model of $R_0$**.

A residual clause mixing retained and exterior variables can only come from a vertex equation meeting $H$. Its exterior variables are among those just determined. Consequently projecting by any model of $R_0$ gives the same retained formula as $\sigma$. A signed map fixing $H$ transports exterior models, so the two projected formulas agree. Each retained vertex has at least two known, individually named ports, and the forbidden tuples on those ports specify its charge. Hence the adjusted charges $a$ agree as well.

This is why inverting the signed map only after making a convenient projection would be unsafe. We first establish rigidity in the actual clause sets and then show independence from the chosen exterior model.

## 6. Count all occurrences that can use one class

Fix a stopped signed class. We know $H$ and $a$. Set $w=n-|V(H)|$, $d=|D|$ and $b=b(H)$. The graph with edge set $D$ on its nonisolated vertices has $w+b$ vertices. Its $b$ retained vertices have degree one in this graph. Let $c$ be its number of components.

Every component touches the retained piece by connectedness of $G$. A component consisting of an edge between retained vertices touches it twice. Any other component with only one attachment would give a bridge of $G$. Thus $2c\le b$.

The prescribed parity of incident labels is $\chi_v$ outside $H$ and $\chi_v\oplus a_v$ at the $b$ attachments. Choose a rooted spanning forest. Giving all nonforest edge labels determines the forest labels uniquely, by the same elimination as in Section 4. We can drop the root equation of each component for this upper bound. Hence there are at most

$$
2^\beta,\qquad \beta=d-w-b+c
$$

permanent label vectors in the class.

**One final vector describes at most one occurrence in this class.** Until two histories first diverge, their data and their proof continuation agree. At a retained step their first different auxiliary choices label the same new set $F$ differently on some edge. That label is permanent and belongs to both final vectors. All other steps were deterministic. This proves the claimed injection even when many label choices use the very same proof child.

Since $g-r(H)=d-w$, each class carries total weight at most

$$
2^{r(H)+\beta}=2^{g-b+c}
\ \le\ 2^{g-\lceil b/2\rceil}
\ \le\ 2^{g-\lfloor(B-1)/2\rfloor}.
$$

The last step uses $b+2\ge B$. Dividing the conserved total $2^g$ by this upper bound proves the claim. Two occurrences sharing a DAG node are in the same signed class by the rules, so the class count lower-bounds the number of branch nodes.

## 7. A deterministic host with large balanced cuts

Use a $t$ by $t$ grid with both coordinates modulo $t$, $t\ge3$. At each cell put a four-cycle with vertices north, east, south, west in that order. Join east to west of the next cell along the row and south to north of the next cell along the column. This gives a simple connected cubic graph with $n=4t^2$ and $M=6t^2$. Cell edges lie on four-cycles. Horizontal edges lie on wraparound row cycles using paths through the cells, and vertical edges have the column analogue.

Colour a balanced cut with two colours. Call a row or column mixed if it contains both colours. Let $p$ and $q$ count mixed rows and columns. Each row, including its whole cell cycles, is connected and bridgeless. Rows are vertex-disjoint. The cut therefore costs at least $2p$ and by the column argument at least $2q$. We use these separately because rows and columns share cell edges.

If either count equals $t$ we are done. Otherwise a constant row and a constant column exist. They intersect, so all constant rows and columns have the same colour. The other colour is confined to the $pq$ cells in both a mixed row and a mixed column. That colour has at least $t^2$ vertices by balance. Hence $4pq\ge t^2$ and $\max(2p,2q)\ge t$. This proves $B\ge t$.

The number of literal occurrences is $O(t^2\log t)$ and each DIMACS index costs $O(\log t)$ bits. The claimed superpolynomial bound in input bits follows.

## 8. Reproduction and scope of the checks

Run these commands from this directory. The Python scripts use only the standard library. The Lean files are independent supporting proofs checked locally against the pinned OpenGoat P vs NP image. The graph, CNF and refutation arguments connecting these lemmas are given above in prose. This is a question evaluated by adoption.

```sh
python3 indexed.py 3 > side3.cnf
python3 check_indexed.py
og lean IndexedFan.lean --hub pnp --warnings
og lean TreeCount.lean --hub pnp --warnings
og lean FrontierMass.lean --hub pnp --warnings
```

| File | What is checked |
| --- | --- |
| [IndexedFan.lean](IndexedFan.lean) | `rigid` proves pointwise identity of the coordinates, signs and occupied digit slots from the fan and singleton correspondences in Section 2. |
| [TreeCount.lean](TreeCount.lean) | `count` proves the exact number of Boolean solutions for distinct pivot variables whose defining rules depend only on free variables and lower pivots. For the spanning trees used above, take lower levels closer to the leaves and put the XOR of the other incidences and charge on the right. |
| [FrontierMass.lean](FrontierMass.lean) | `lower_bound` proves the class bound on an abstract finite tree with the stated branching and collision hypotheses. `next_piece` proves the balanced-prefix implication, and `grid_boundary` proves the two-direction cut inequality. |
| [indexed.py](indexed.py) | Generates the graph and formula from a side length. For side three the header is `p cnf 810 4734`. |
| [check_indexed.py](check_indexed.py) | Checks 40,800 candidate maps on one- and two-digit blocks after the constant-model filter. It also checks the row and column graphs for sides three through eight and parses the first DIMACS instance. |

Two small tests target the distinction between the actual residual and the auxiliary histories.

* On $K_4$ with charge one at vertex zero, query any bit of edge $01$ and any bit of edge $02$, with all four answer pairs. The test renames variables and flips signs, recovers the retained triangle from the clauses, solves the exterior and checks that forcing the opposite value at each surviving boundary port is impossible. It checks every projected clause in all 324 cases, both directly and after simplification.
* Subdivide one edge of $K_4$ twice with vertices $p,q$. Join them respectively to the two degree-two vertices of a disjoint diamond ($K_4$ minus one edge). Query the first attachment. The other attachment becomes a bridge. With zero charges on the diamond, eight auxiliary extensions fall into just two boundary vectors, each of multiplicity four. The test also checks the mass equality on this step.

## Relation to earlier work

The [mobile-defect argument](https://github.com/goldaj/p-vs-np/blob/1524cc5eec6e22669b22852a59d4bce635f10978/research/opengoat/0638e4046b26/README.md) explains the retained contradiction and why counting raw paths can fail. The [seven-bit construction](https://github.com/goldaj/p-vs-np/blob/6da7254baec1625632cfc08c8ec935bb2de2eeb4/research/opengoat/d0471e91ac58/LowerBound.md) addresses a different, fixed-size block. Here logarithmic indices give exact pointwise rigidity and the weighted argument handles discarded cycles without a girth condition.

For related work on distinguishing gadgets in another proof system, see Stefan Szeider, [*The Complexity of Resolution with Generalized Symmetry Rules*, Lemma 17](https://ac.tuwien.ac.at/files/pub/Szeider05e.pdf#page=13). The proof above treats isomorphism of restricted clause sets directly.
