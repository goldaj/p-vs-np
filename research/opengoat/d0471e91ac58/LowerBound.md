# An adaptive lower bound for the decorated seven-bit construction

This is a proposed mathematical proof for [OpenGoat question d0471e91ac58](https://opengoat.com/pnp/lemmas/d0471e91ac58). The full proof below is an argument on paper. The accompanying checks have narrower scopes.

## Statement and proof model

There is a sequence of connected simple cubic graphs on $n$ vertices with the following property. Put an arbitrary odd total charge on the vertices, choose the port order of each edge arbitrarily, and form the decorated formula in the question. Write $s=\lfloor\sqrt n\rfloor$. Every refutation in the specified system has at least

$$
2^{s-o(s)}
$$

distinct residuals up to signed isomorphism. The input has $O(n\log n)$ bits with ordinary indexing, so this is a superpolynomial size bound.

An edge has seven separate bits. Its clauses forbid the two constant assignments on each of $145,167,246,257,347,356$, with the extra positive clause $124$. Its ports 1 and 2 go to the two endpoints. The four vertex clauses exclude precisely the incident port triples with XOR different from the vertex charge.

The rules are the ones in [b3151f2937d6](https://opengoat.com/pnp/lemmas/b3151f2937d6). One may branch on any unassigned bit, substitute a unit, satisfy a pure literal, delete a subsumed clause, refute an independent variable component, or reuse a refuted residual by a signed variable bijection and clause reordering. A leaf must exhibit an empty clause or valid reuse. The argument allows arbitrary interleavings of these rules. It relies on the requirement that a reuse map matches actual formulas. There is no rule here that replaces a block by the equality of its two ports.

The result concerns this proof system on one family. It gives no separation of complexity classes.

## The argument in brief

The extra clause fixes the sign convention of every intact block. A query on a private bit can still leave both port values possible. To track those queries, choose two specific extensions of the port values. After a single ambiguous pin the chosen value has a strict local majority, identifiable from the residual alone. This makes the parity charges on the large untouched part recoverable up to an **unsigned** graph isomorphism.

Follow a refutation, keeping both branches of a query on that large part and just one consistent branch elsewhere. After $s$ retained choices there are $2^s$ histories. We bound losses from two sources separately.

* The same labelled core and charges permit at most $2^{o(s)}$ histories, by the dimension of a cycle space on the removed edges.
* A core has at most $2^{o(s)}$ placements in the original graph. This is stronger than asymmetry of the original graph. A placement may move vertices near holes and may send the core to a different subgraph.

All choices in this counting argument are for the lower bound. They are never additional inferences available to a refuter.

## 1. Host graphs

Use a sequence of simple cubic graphs $G$ satisfying the following properties. The existence proof is in Section 7.

1. Their edge expansion is bounded below by an absolute $h>0$ and their girth tends to infinity.
2. Every sequence of sets $U$ of $o(n)$ vertices spans at most $(1+o(1))|U|$ edges.
3. Any sequence of vertex permutations sending all but $o(n)$ edges to edges moves only $o(n)$ vertices.

All little-oh assertions hold along subsequences as well. In particular the bounds derived from them may be used for worst-case choices at each order. The graphs are bridgeless for large $n$. In fact the smaller side of a bridge has at most $1/h$ vertices by expansion, but its degree sum forces a cycle there.

For any subgraph on $O(s)$ vertices the binary cycle rank is $o(s)$. Delete tree components. The remaining components have at least the girth many vertices each, hence there are $o(s)$ of them. Apply property 2 and the formula $|E|-|V|+\#\text{components}$.

### The large block after a few deletions

Let $Q$ be at most $s$ edges whose deletion leaves $G-Q$ connected. Delete its bridges, contract each remaining connected component to a node, and weight the nodes of the resulting tree by their vertex counts. Choose a weighted centroid, so each attached subtree has at most $n/2$ vertices. Such a node is found by moving toward any side of weight greater than $n/2$ until none remains.

For a hanging subtree with vertex set $U_i$, let $r_i$ count edges of $Q$ crossing its cut. The original boundary has size $1+r_i$, so $r_i\ge1$ by bridgelessness and $h|U_i|\le1+r_i$. Since $\sum_i r_i\le2|Q|$, at most $4|Q|/h$ vertices lie outside the centroid component.

Call this component $H=H(Q)$. It is the unique component of more than $n/2$ vertices after bridge deletion. Every edge of $H$ is on a cycle, and its minimum degree is at least two. The edge set

$$
D=E(G)\setminus E(H)
$$

has size $O(s)$, since it is contained in $Q$ and the edges incident to omitted vertices. Deleting any further edge of $H$ preserves connectivity of $G-Q$. When the new deletion count is still at most $s$, the next large block is contained in the old one. Deletion creates no cycles, and two sets of more than $n/2$ vertices intersect.

## 2. Two extensions and the local majority rule

Use the word

$$
w(t)=(t,t,t,1-t,1-t,1-t,1-t)
$$

on a block of value $t$. Both words satisfy the decorated block and they differ at **every** bit.

In any satisfying word, bits 1, 2 and 3 equal a common value $t$, and at most one of bits 4 through 7 equals $t$. Indeed the three perfect matchings on the last four bits have common third bits 1, 2 and 3 respectively. A two-two colour split gives one matching with a constant pair of each colour, which is impossible. Otherwise each matching has a pair of the majority colour, forcing its third bit to the opposite colour. Conversely those conditions satisfy all six line constraints. The decoration additionally requires bit 4 to be one when $t=0$.

Here is the complete one-pin table. Entries count assignments of the **six remaining variables**, with the first count for port value zero and the second for one.

| Pin | Counts | Chosen value in $w(t)$ |
|---|---:|---:|
| Any of 1, 2, 3 set to zero | 4, 0 | 0 |
| Any of 1, 2, 3 set to one | 0, 5 | 1 |
| 4 set to zero | 0, 4 | 1 |
| 4 set to one | 4, 1 | 0 |
| Any of 5, 6, 7 set to zero | 1, 4 | 1 |
| Any of 5, 6, 7 set to one | 3, 1 | 0 |

A first canonical pin either forces $t$ or leaves $t$ with a strict majority. A second distinct canonical pin forces $t$. For two pins among bits 4 through 7 this follows because they have the same value $1-t$. A pin in 1 through 3 already determines $t$.

Call complementary ternary clauses a **pair** and count their support once. The ambiguous one-pin rows have exactly three paired ternary supports on six variables. They form a triangle of lines, with three variables of incidence one, the tips, and three of incidence two. The tips are bits 1, 2 and 3. Every one of the six variables takes both values in some local models. This follows directly by choosing the possible exceptional bit among 4 through 7 in the classification above. No unit or pure literal appears. The shortened lines cannot subsume a different line because two lines share at most one bit. Subsumption can remove a redundant decoration and does not change the local models.

The following rule does not use a port label. Take a connected component of paired ternary supports under nonempty intersection. Require exactly three such supports on six variables with incidence multiset $1,1,1,2,2,2$. On the clauses induced by the six variables, require that all six bit positions are nonconstant across the models. At each tip with a strict majority, record the majority literal. This rule commutes with every signed variable bijection. A vote is a device for decoding a history, with no change to the proof rules.

The table explains why the rule works on a single pin. Section 4 checks that the rule applies safely in an arbitrary residual, including after component deletion.

## 3. Following an arbitrary refutation

Unfold the refutation for analysis only. At a reuse, carry the signed map through the continuation in reverse so that every occurrence is represented on its original coordinates. This is possible because each allowed inference transports under a signed bijection. Fix the given proof, including its choices of pivot, component and target for every reuse.

Start with $Q=\varnothing$ and $H=G$. The edges of $Q$ are exactly the edges on which we have retained a binary choice. We keep the following data.

* Each edge $e$ in $D$ has a permanent label $t_e$. These labels satisfy the original vertex equations outside $H$. At a vertex in $H$ its adjusted charge is the original charge XOR all incident labels in $D$. The adjusted charges have odd total XOR.
* On the still occurring variables outside the blocks of $H$, maintain values $\sigma$. Substituting $\sigma$ in the actual residual $R$ gives exactly the decorated formula on $H$ with these adjusted charges. At a degree-two vertex this means the two clauses forbidding the wrong pairs.
* When an edge first leaves $H$, its values are initialized by $w(t_e)$. Thereafter we follow those values unless a pure step changes one as explained below. The permanent label used for parity accounting never changes.

At the start the claims hold with no outside values. The charged formula on $H$ is connected, contains no empty clause, unit or pure literal, and has no proper subsumption. In particular its edge blocks are completely intact. A vertex clause involves at least two different edge blocks, and clauses of a block remain on incomparable supports. Its variables retain both signs.

### A retained choice

If the proof branches on a bit of an edge $e$ of $H$, the two replies given by $w(0),w(1)$ are opposite. Retain both and add $e$ to $Q$, giving it the corresponding label. Write $H'$ for the next large block. We need the labels on the other newly external edges.

The graph $H-e$ is connected and contains $H'$. Contract the connected $H'$ to a temporary root. Set values on non-tree edges arbitrarily in a fixed order, keeping the already chosen $t_e$ out of this graph. Solve the vertex equations away from the root from the leaves inward along a spanning tree. The right sides already account for earlier labels and $t_e$. Every newly omitted vertex equation is satisfied. There is no requirement to satisfy the root. This is just a way to select the outside values for the argument.

Substitute the corresponding canonical words on the newly external blocks. The actual pivot agrees by construction. The induced clauses on $H'$ are precisely its block clauses and the vertex clauses at its adjusted charges. Summing all original charges modulo two shows that the new total is odd, since every edge label is counted twice and all omitted equations hold.

### All other proof steps

For any other branch keep only the reply chosen by $\sigma$. A unit must be outside $H$ and agree with $\sigma$, since otherwise a unit or an empty clause would remain on substitution. Subsumption deletion preserves the projection. If a surviving clause were deleted, the subsuming clause would also survive with a subset of its literals, and the projected formula has no strict containment. Equal copies have no effect.

A pure step cannot remove a variable of $H$. If its satisfying value disagrees with $\sigma$, change the outside value to satisfy it. This change can only remove touched clauses. We detail why none of them is needed by the projection.

Any still present outside variable occurring in a clause with $H$ is a port $z$ at a vertex with two intact $H$ ports. At that vertex, as long as $z$ is unset, there are four parity clauses, two of each sign on $z$. A clause from elsewhere can subsume one only by a unit on one of the three variables. There is no unit on the two $H$ ports. A unit on $z$ can remove only clauses of its own sign and forces that same value in $\sigma$. It remains present until assigned, since the opposite clauses still connect $z$ to $H$. Component deletion cannot separate clauses sharing an intact $H$ port. Thus a pure step disagreeing with $\sigma$ touches no clause involving $H$.

All blocks of $H$ are in a single component of $R$, since even after substitution their formula is connected. Every other component is satisfied by $\sigma$. A sound subproof cannot refute any such component. When a component is discarded, save its current satisfying assignment from $\sigma$ for later lifting.

It follows that the projected formula persists until the next retained query. The finite acyclic proof cannot reach an empty clause on a retained path before $s$ choices, since its projection would also contain that clause. We obtain $2^s$ histories at the cut just after the $s$-th retained query. All auxiliary choices may be fixed deterministically. In particular, if two histories first diverge, they have made opposite choices on the same edge, whose label is permanent.

## 4. Decoding the charged graph from the actual residual

The decoder need not be efficient. Its purpose is to prove that a signed equivalence of residuals implies an ordinary isomorphism of their adjusted charged graphs.

### 4.1 Recognizing the large block

The four original parity triples at a vertex have no complementary pair, since complementing three bits changes parity. A restriction cannot create a new ternary. Distinct original supports of this size cannot become equal without losing width. So every paired ternary lies in an edge block.

Recognize intact blocks by a connected component of six paired supports of the specified pattern, together with the decoration. In that component the three variables of paired incidence two are 1, 2 and 3. The two of them in the decoration are the ports. The decoration also specifies their sign convention. Thus any signed match of intact blocks preserves port values, with a possible exchange of the endpoints. Every edge of $H$ is recognized. No edge in $Q$ can be recognized because a bit on it has been queried.

Make one abstract edge per recognized block. Identify two port ends of **different** blocks when they occur in a common clause, taking the transitive closure. In particular the decoration within a block never identifies its two endpoints. Each identification is at a genuine original vertex. Missing clauses can at worst split a vertex. All adjacencies between the $H$ ends at a vertex remain visible by the projection in Section 3.

Any cycle in this reconstructed graph yields a closed trail of distinct edges in $G-Q$, so it uses no bridge of $G-Q$. The connected block on the $H$ edges is therefore recovered exactly by deleting bridges and taking the largest component by edge count. It has at least $n-O(s)$ edges and every competitor has only $O(s)$. In particular no orientation of a deleted or partial block is needed at this step.

### 4.2 Fixing the exterior choices intrinsically

Let $R_0$ consist of the clauses of $R$ that contain **no** variable of the recovered $H$ blocks. It is satisfiable by $\sigma$. In $R_0$ close units, retaining the forced values. This closure is independent of order on a satisfiable formula. Each propagated literal is required in every model. Two simultaneously available units cannot conflict, and assigning one leaves the other available unless it is the same literal. Every step removes a variable, so commuting these steps gives the same closure.

On the unit-closed exterior apply the triangle rule of Section 2. Require the recorded tip values in addition to the exterior clauses. We establish two facts.

**Fact A. The recorded values are consistent with $\sigma$.** Paired components cannot mix original blocks. A selected triangle uses six still visible variables of one block. They have never been assigned or discarded. No unit on one of them can have been used to subsume a clause and then disappeared. Such a unit would stay until assignment or removal of its whole component, and exterior unit closure would assign it if it were still present.

If the seventh variable had never been fixed, a full block would retain all six paired supports. Indeed, the first loss of a block clause before a pin can only be by an outside unit on a port. A unit on the seventh variable cannot disappear by a component split while the six variables remain. The clauses with its opposite sign connect it to the others. Closing exterior units includes such a pin. No such unit comes from a vertex meeting $H$, because every such vertex has at least two untouched ports.

Consequently a selected triangle is on the six variables left by one pin. Its induced clauses have exactly the local models of that pin. Outside clauses intersect the block in at most one variable, so they can delete internal clauses only through a unit, already accounted for. A split cannot discard a clause involving one of the six surviving variables. Redundant clauses do not affect the model count.

A pin on 1, 2 or 3, or pinning 4 to zero, forces some of the six variables and fails the nonconstant test. In every remaining case the unique pin is on a private bit among 4 through 7. Before this first pin, such a bit cannot be pure or forced in a full block, and an external unit acts only on a port. Its choice was therefore canonical. The three tips still have the selected value under $\sigma$ because no second variable of this block has been assigned. The majority table proves Fact A.

**Fact B. Every model of this augmented exterior lifts to an assignment of all original exterior blocks and all original vertex equations outside $H$, with the prescribed values on every edge of $Q$.** First undo unit closure. Then reverse the history, restoring substituted values and saved assignments on discarded components. Subsumption steps lift because their subsuming clauses are satisfied. To see that this argument applies to the exterior alone, observe that every original vertex clause at a vertex of the final $H$ always contains at least two of its untouched ports. No clause with those variables can subsume an exterior clause. No exterior equation needs a variable in $H$. Discarded components contained no final $H$ variable and have saved models.

It remains to check the labels on $Q$. Such an edge started with a canonical first pin, made while its entire block was intact. If that pin fixes its port value, every lift already respects it. Otherwise the three paired lines of the ambiguous triangle connect all six remaining variables. The block has no pure or unit, even after internal subsumptions. Until a second pin or a port unit occurs, this connected block stays whole or is discarded whole.

* A second unrestricted query on the block uses the other canonical values in $\sigma$. Two canonical pins force the selected port value. A unit from a vertex is on a port and agrees with $\sigma$. At the point where it occurs this vertex cannot belong to the final $H$, so the unit is an exterior constraint. Even if used first for subsumption, its value is required in every lift. A pure step cannot intervene before one of these events.
* If the ambiguous component disappears intact, the saved assignment uses the selected port value.
* Otherwise it remains as the six-variable triangle, or exterior unit closure has already fixed its port. In the triangle case the majority rule fixes precisely the selected value.

These cases establish Fact B. In particular they address the possible loss of model multiplicity under pure literal elimination. No uniformity of the multiplicities of lifted models is used.

### 4.3 Recovering charges

Choose any model of the augmented exterior. A boundary edge of $H$ outside $Q$ is a bridge of $G-Q$. On the side away from $H$, XOR all vertex equations. Internal edges cancel. The only other crossing edges are in $Q$, whose port values are fixed by Fact B. Thus the bridge label is uniquely determined and equals its recorded value. Boundary edges in $Q$ already have their recorded labels.

All exterior variables occurring in clauses with $H$ are such boundary ports. Their values agree with $\sigma$ whenever they still occur. Substitution in $R$ therefore gives the same charged $H$ for every model chosen. Signing and renaming commute with the decoder, and the decoration fixes the port signs on $H$. The remaining vertex clauses identify the charges in those signs. Hence a signed isomorphism of two residuals implies a charge-preserving graph isomorphism between their large blocks.

## 5. Counting possible placements of the large block

Fix one labelled copy $H$ arising at the cut. We claim that there are at most $2^{o(s)}$ injective graph maps from $H$ into $G$. No induced-subgraph condition is imposed.

Write $X=V(H)$. Each map extends to a permutation of all $n$ vertices by an arbitrary bijection of the two complements. All edges of $H$ land on edges, so at most $O(s)$ edges of $G$ can fail to do so. By property 3 of Section 1, each individual embedding moves only $o(n)$ vertices. A bound for the union of their moved sets needs an additional argument.

### The union of movable sets

For any subfamily of the embeddings define

* $A\subseteq X$ to be the vertices moved by some map in the subfamily,
* $B$ to be the image vertices outside $X$ used by the subfamily,
* $W\subseteq X\setminus A$ to be the neighbours of $A$ in $H$ fixed by the whole subfamily.

Set $L=A\cup B\cup W$. We have $|B|=O(s)$ and $|W|\le3|A|$. Every vertex of $G[L]$ has degree at least two when $L$ is nonempty.

* A vertex of $A$ keeps all its neighbours in $H$ inside $L$.
* A vertex of $B$ is the image of a moved vertex. Its at least two neighbours coming from $H$ lie in $L$, because an image in the fixed set can only be the original fixed vertex itself.
* A vertex of $W$ has a neighbour in $A$. A map moving that neighbour supplies a second, distinct neighbour in $L$.

All but $O(s)$ vertices of $H$ have degree three in $H$, as $O(s)$ original edges are missing. Thus at least $|A|-O(s)$ vertices have degree three in $G[L]$. Whenever $|A|=o(n)$, property 2 gives

$$
|A|-O(s)\ \le\ 2|E(G[L])|-2|L|\ \le\ o(|L|).
$$

Since $|L|\le4|A|+O(s)$, this forces $|A|=O(s)$ with a uniform constant for such subfamilies. For clarity, write $Cs$ for a uniform bound on the number of degree deficits in $H$ and on $n-|X|$, with $C\ge1$. Add the maps one by one. If $|A|$ ever reaches $4Cs$, take the first crossing. The previous union was $O(s)$ and the new map moves $o(n)$ points, so this union is $o(n)$. Yet $|A|-Cs\ge3|A|/4$ and $|L|\le4|A|+Cs$, contradicting the displayed estimate along any infinite sequence of such crossings.

Apply this to all embeddings. The common host $G[L]$ has $O(s)$ vertices, $o(s)$ degree-three vertices and cycle rank $o(s)$.

### Counting images inside this host

Let $J$ have the edges of $H$ incident to $A$, with vertex set $A\cup W$. All other edges of $H$ have both ends fixed. An image of $J$ is contained in $G[L]$. If $A$ is empty, the only embedding is the identity on $H$, so suppose $A$ is nonempty. At a vertex of $W$ its degree is fixed. Elsewhere its degree is zero, two or three, because every moved-domain vertex carries all its $H$ incidences in $J$. In particular the degree parity can vary only on the $o(s)$ degree-three vertices of the host.

For each parity vector all candidate edge sets differ by binary even subgraphs of $G[L]$. Their number is bounded by two to the cycle rank. One can see this by fixing the edges outside a spanning forest and solving the parity equations from its leaves. There are therefore at most $2^{o(s)}$ image edge sets.

For a fixed image, count maps fixing $W$ pointwise. Every component of $J$ meets $W$, since $H$ is connected and $A$ is a proper subset of $X$. If a component has a degree-one vertex, this vertex belongs to $W$ and fixes the first edge of a traversal. Otherwise the component contains a cycle. There are at most $o(s)$ such components, and a specified root in $W$ gives at most six ways to order its incident image edges. During a traversal each reached degree-two vertex has at most one continuation after its incoming edge is fixed. Each reached degree-three vertex offers at most two. There are only $o(s)$ degree-three vertices. This gives another factor $2^{o(s)}$, proving the placement claim.

## 6. Counting histories

For one fixed, labelled, adjusted $H$, the permanent labels on $D$ have prescribed XOR at every original vertex. Outside $H$ it is the original charge. Inside $H$ it is the difference of the original and adjusted charges. The difference of any two such labellings is an even edge set on $D$. This graph has $O(s)$ edges, so its cycle rank is $o(s)$ by Section 1. Thus there are at most $2^{o(s)}$ possible label vectors.

A given vector for the fixed $H$ occurs on at most one history. Otherwise the first divergence assigns opposite permanent labels to one edge. The edge is in $Q$ along both paths and therefore in $D$ for both final copies of $H$. This contradicts equality of the label vectors. The choice of which edges entered $Q$ does not cost another factor.

By Section 4 a single signed residual class gives only one isomorphism type of adjusted charged graph. By Section 5 it has at most $2^{o(s)}$ labelled placements, each carrying its prescribed charges. Consequently at most $2^{o(s)}$ of the $2^s$ histories can meet any one class. The cut requires at least $2^{s-o(s)}$ different classes.

The count can be made immediately after the retained branch or after the ensuing simplifications and before the next retained query. The same projection and reconstruction apply throughout that interval. Grouping a trail into one recorded operation or sharing a signed copy cannot avoid the bound.

## 7. Existence of the graph sequence

Here are details to avoid assuming a strong robustness theorem for degree three. Use the pairing model on three labelled slots at each of $n$ labelled vertices, with $n$ even. All pairings are equally likely. The argument needs positive probability of large **fixed** girth, together with several events of probability tending to one.

### Short cycles

For each fixed $g$, the probability of no cycle of length at most $g$, including loops and parallel pairs, tends to a positive constant. For completeness, a specified set of $j$ disjoint slot pairs occurs with probability

$$
\prod_{i=0}^{j-1}(3n-2i-1)^{-1}.
$$

The expected number of cycles of length $\ell$ tends to $2^\ell/(2\ell)$, by ordering the vertices, choosing an ordered pair of the three slots at each vertex and dividing by $2\ell$. The same count for any fixed tuple of vertex-disjoint cycles factors asymptotically. Distinct overlapping cycles have a union with more edges than vertices in some component and no tree component. Their total contribution to each fixed factorial moment is $O(1/n)$. Thus the factorial moments of the total short-cycle count tend to the powers of $\lambda=\sum_{\ell=1}^g 2^\ell/(2\ell)$. The even and odd inclusion-exclusion bounds, followed by increasing the truncation order, give the limit $e^{-\lambda}$ for zero cycles.

For the corresponding estimate conditional on simplicity, see also [McKay, Wormald and Wysocka, *Short cycles in random regular graphs*, Corollary 1](https://users.monash.edu/~nwormald/papers/girth.pdf#page=3).

### Small-set sparsity and expansion

Fix $\delta>0$. For a given set of $u$ vertices to span at least $j=\lceil(1+\delta)u\rceil$ edges, some $j$ disjoint pairs among its $3u$ slots must be present. When $2j>3u$ the event is impossible. Otherwise for $u\le n/2$ the union bound over sets and pairs is at most

$$
\binom nu \frac{(3u)^{2j}}{2^j j!}(3n-2j)^{-j}
\ \le\ \big[C_0(u/n)^\delta\big]^u
$$

for an absolute constant $C_0$. Choose a small $\epsilon_\delta>0$ making the base at most $1/2$ throughout $u\le\epsilon_\delta n$. Summation tends to zero by the geometric majorant and convergence for each fixed $u$. This yields property 2 by imposing these bounds successively for $\delta=1/j$.

For expansion, first fix $\delta=1/4$. On the corresponding small sets we have at least $u/2$ boundary edges. For $x=u/n$ in the remaining compact interval $[\epsilon_{1/4},1/2]$, the expected number of sets with exactly $b$ boundary edges is

$$
\binom nu
\frac{\binom{3u}b\binom{3(n-u)}b b!\,(3u-b-1)!!\,(3(n-u)-b-1)!!}
{(3n-1)!!},
$$

with impossible parities omitted and $(-1)!!=1$. At $b/n=0$ the exponential rate per vertex is $-\tfrac12 H(x)$, where $H$ is binary entropy in natural logarithms. Indeed the choice of the set contributes $H(x)$ and the two internal pairings contribute $-\tfrac32 H(x)$ relative to the denominator. Stirling's formula and $(2a-1)!!=(2a)!/(2^a a!)$ give the following rate for $y=b/n$, with $a=3x$, $c=3(1-x)$, $0\log0=0$ and uniform $O(\log n/n)$ error.

$$
H(x)+aH(y/a)+cH(y/c)+y\log y
+\frac{a-y}{2}\log(a-y)+\frac{c-y}{2}\log(c-y)-\frac32\log3 .
$$

This is continuous near $y=0$. Hence for sufficiently small absolute $h>0$ the rate stays strictly negative throughout $0\le b\le hu$ on this compact interval. Summing over the possible $(u,b)$ proves expansion with probability tending to one.

### Large moves cannot preserve almost all edges

Let a vertex permutation have transposition length $\ell$, equal to $n$ minus its number of cycles including fixed points. If it moves $k$ vertices then $\ell\ge k/2$. There are at most $2^n n^\ell$ permutations of length $\ell$. To see this, insert vertices in increasing order into cycle notation. Each insertion either starts a singleton cycle or chooses an existing predecessor. Exactly $\ell$ insertions choose a predecessor.

Suppose a permutation on a simple paired graph sends all but $b$ edges to edges. It admits a lift $\pi$ to the slots that respects the pairing on all the good edges. Specify each slot of a good edge by the slot at its image endpoint on the corresponding image edge, then complete each vertex's slot bijection arbitrarily. There are at most $6^n$ lifts. Each cycle of the vertex permutation lifts to at most three slot cycles, so $\pi$ has at most $3(n-\ell)$ cycles.

Fix a lift and a choice of the at most $2b$ exceptional slots. Start with the directed arcs $a\to\pi(a)$ and remove the outgoing arcs of exceptional slots. There are at most $3(n-\ell)+2b$ components, each a directed path or cycle, with isolated points counted as paths. The pairing involution is an automorphism of this directed graph. In fact exceptions are whole matched edges, and on every remaining arc the involution commutes with the lift.

On a component mapped to itself, a fixed-point-free involution has at most one choice, the half-turn of an even directed cycle. For a component exchanged with another, choosing the image of a specified point determines both directions of the exchange. If there are $c$ components, this gives at most $2^c(3n)^{c/2}$ pairings, by treating the first unprocessed component at each step. The choices of exceptional slots cost at most $2^{3n}$.

The denominator $(3n-1)!!$ is $n^{3n/2}\exp(O(n))$. After summing over the lifts, permutations of length $\ell$ and exceptions, the probability for a given length and at most $b$ bad edges is bounded by

$$
\exp(O(n))\, n^{-\ell/2+b}.
$$

For every fixed $\eta>0$, summing over $\ell\ge\eta n/2$ with $b\le\eta n/8$ gives a quantity tending to zero. This proves property 3 by imposing these bounds successively for $\eta=1/j$. The calculation need only count pairings that give simple graphs, which is exactly the event used here.

### Simultaneous selection

At step $j$ require girth greater than $j+2$, the fixed expansion bound and the first $j$ sparsity and permutation conditions. For large enough even $n$ the girth event has positive limiting probability at this fixed step and the other failures have total probability tending to zero. Pick one graph at an increasing order meeting all conditions. The resulting sequence satisfies properties 1–3. The lower bound is existential and requires no efficient procedure for sampling the hosts.

## Scope of verification

The combinatorial proof is the argument above. The [companion files](README.md#checks) check the local table, explore branching and simplification inside a block, and recover the charged core on scrambled examples. The Lean lemmas verify the finite pin implications and majority inequalities. The asymptotic graph and proof-system arguments remain for mathematical review.
