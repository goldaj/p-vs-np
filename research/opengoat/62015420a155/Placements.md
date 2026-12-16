# How many times can the largest bridgeless piece occur?

## Statement

For a simple cubic graph $G$ on $n$ vertices and an integer $s$, remove at most $s$ edges and then every remaining bridge. Take a largest connected component of the result. For each abstract graph $H$ obtained in this way, count the distinct isomorphisms from $H$ onto such a component of $G$. Use all the deletions together. Repeated occurrences of the same map count once. Distinct automorphisms count separately. Let $M(G,s)$ be the largest count over $H$.

**Proposed theorem.** There is a sequence of simple cubic expanders of girth tending to infinity on which

$$
\log_2 M(G,s)=\Theta(s/\log n)
\qquad (n^{2/5}\le s\le n^{3/5}).
$$

In particular the answer to [OpenGoat question 62015420a155](https://opengoat.com/pnp/lemmas/62015420a155) at $s=\lfloor\sqrt n\rfloor$ is yes. The upper bound even counts injections sending each edge of $H$ to an edge of $G$, without asking whether their images can arise from the removals. The lower bound uses distinct images that actually occur. It makes no claim that all these removals can occur in one particular adaptive refutation.

This develops the movable-set argument in our [earlier proposal, Sections 1, 5 and 7](https://github.com/goldaj/p-vs-np/blob/6da7254baec1625632cfc08c8ec935bb2de2eeb4/research/opengoat/d0471e91ac58/LowerBound.md). The new ingredients are a uniform logarithmic saving, an explicit code using chains in the common host, a treatment of disconnected deletions, and a matching lower bound from interchangeable half-cycles. The graph argument is given in full here. Write $\log$ for the natural logarithm.

## 1. Host conditions

Write $e(U)$ for the number of edges spanned by $U$. We use the following properties along the sequence. Section 5 establishes them simultaneously.

1. For a fixed $h>0$, every vertex set of size at most $n/2$ has at least $h$ times its size in boundary edges. Girth tends to infinity.
2. There is a fixed $\epsilon>0$ such that $e(U)\le(1+1/16)|U|$ for $|U|\le\epsilon n$.
3. For $n^{1/3}\le |U|\le n^{2/3}$ we have $e(U)-|U|\le 24|U|/\log n$.
4. There are at most $n^{1/3}$ cycles of length at most $\lfloor\log n/(6\log 3)\rfloor$.
5. Every permutation sending all but $o(n)$ edges to edges moves only $o(n)$ vertices, also along subsequences.

In particular, for any fixed $C$, every $U$ of size at most $Cs$ satisfies

$$
e(U)-|U|\le O(s/\log n).
$$

Indeed $Cs\le n^{2/3}$ eventually, and for $|U|<n^{1/3}$ the crude cubic bound suffices since $n^{1/3}=o(s/\log n)$. The number of vertex-disjoint cycles on any such $U$ is also $O(s/\log n)$, by condition 4 for the short cycles and the vertex budget for all longer ones.

## 2. Arbitrary deletions leave a single large piece

For large $n$, $G$ has no bridge. The smaller side of a bridge would have at most $1/h$ vertices and would contain a cycle, by the cubic degree sum.

Let $Q$ be any set of at most $s$ edges. If every connected component of $G-Q$ had size at most $n/2$, expansion summed over components would give $hn\le 2s$. Thus there is a component of size greater than $n/2$.

In this component contract each piece left by bridge deletion to a node, weighted by its number of vertices. The bridges form a tree. Take a weighted centroid, so that each hanging subtree has weight at most $n/2$. One can repeatedly move toward a side with more than half of the total tree weight. No step can be reversed and the tree is finite.

The sets $U_i$ outside the centroid piece consist of the hanging subtrees and the other connected components of $G-Q$, each taken separately. All have size at most $n/2$. Let $r_i$ count edges of $Q$ crossing the boundary of $U_i$. There is at most one surviving boundary edge. Since $G$ is connected and bridgeless, $r_i\ge1$. Consequently

$$
h\sum_i |U_i|\le \sum_i(1+r_i)\le2\sum_i r_i\le4s.
$$

The centroid piece $H$ therefore contains $n-O(s)$ vertices. It is the unique largest piece and has minimum degree two or more, since every edge remaining after bridge deletion lies on a cycle. All edges missing from $H$ belong to $Q$ or touch an omitted vertex. Hence only $O(s)$ edges are missing, and only $O(s)$ vertices in $H$ have degree two.

## 3. Upper bound including automorphisms

Fix one actual copy of $H$, with vertex set $X$. This identifies all maps under consideration with injections $f:X\to V(G)$ carrying edges to edges. Include every such injection. Extend each one to a permutation by matching unused vertices arbitrarily. At most $O(s)$ edges can fail. Condition 5 implies that even the largest number of vertices moved by any one map is $o(n)$. We next control the union over **all** maps.

### A common host for the moving edges

For any subfamily let $A$ be the set of vertices in $X$ moved by at least one map, $B$ the set of images outside $X$ used by any map and $W=N_H(A)\setminus A$. Every vertex of $W$ is fixed. Let $L=G[A\cup B\cup W]$. Choose $D\ge1$ independent of $n,s,H$ such that both $n-|X|$ and the number of degree-two vertices of $H$ are bounded by $Ds$.

Each vertex of $A$ retains all its $H$-neighbours in $L$. A vertex of $B$ has at least two neighbours there, obtained by mapping the neighbours of its preimage. In fact injectivity prevents a moved vertex from mapping to a vertex fixed by all maps. Finally, a vertex of $W$ is adjacent to a moved vertex and also to its distinct image under a map moving it. Thus $L$ has minimum degree at least two whenever it is nonempty.

Let $a=|A|$, $v=|V(L)|$, and let $t$ count degree-three vertices of $L$, called forks below. For $v\le\epsilon n$,

$$
a-Ds\le t=2|E(L)|-2v\le v/8,\qquad v\le4a+Ds.
$$

This implies $a\le9Ds/4$. Add the maps one at a time. If $a$ ever reaches $3Ds$, its value at the first crossing is $o(n)$ because the previous union was smaller than $3Ds$ and a single map moves $o(n)$ vertices. Then $v\le\epsilon n$ and the displayed inequality forbids that crossing. This argument applies along every possible sequence of counterexamples.

For the whole family, $v=O(s)$ and $A$ is a proper subset of $X$. By Section 1 both $t$ and the number $z$ of components of $L$ that are cycles are $O(s/\log n)$.

### A finite code for placements

Take $J$ to be the subgraph of $H$ with edges incident to $A$ and vertex set $A\cup W$. All other edges of $H$ are fixed. The image of $J$ lies in $L$. If $A$ is empty there is just one map.

**Image edges.** Mark each host edge by one bit according as it belongs to the image of $J$. At a degree-two host vertex in $W$ the two bits have prescribed sum modulo two, since its image degree equals its degree in $J$. At any other degree-two host vertex both bits agree. Such a vertex is either unused or the image of a vertex in $A$, which brings all its $H$ incidences.

Starting at each fork, follow chains through degree-two vertices until reaching a fork again, possibly the same one. Each chain accounts for two of the $3t$ fork incidences. Use one more chain per cycle component. Thus there are $3t/2+z$ chains. One bit per chain determines every image edge by propagation at degree-two vertices.

**Maps for an image.** Every component of $J$ meets $W$, by connectivity of $H$ and $A\ne X$. Every leaf lies in $W$ and hence is fixed. Root each component with a leaf at one such leaf. Its first edge is determined in the image. For each other component, root at a specified vertex in $W$. Ordering its incident image edges costs at most six choices. Each of these latter components contains a cycle, so there are at most $t+z$ of them. Indeed, their cycles are vertex-disjoint in $L$, and a cycle missing all forks must itself be a whole component of $L$.

Traverse from the roots in a fixed order. Once the incoming edge is known, each degree-two vertex has at most one continuation and each degree-three vertex offers at most two. There are at most $t$ degree-three vertices in $J$, since $J$ itself is contained in $L$. Extra consistency requirements can only decrease the count. Fixed roots exclude permutations between different components. We obtain the explicit bound

$$
2^{3t/2+z}\,6^{t+z}\,2^t\le 2^{6t+4z}=2^{O(s/\log n)}.
$$

This includes distinct maps with identical images.

## 4. A matching lower bound from actual deletions

We show that the logarithmic denominator cannot be improved on this family. The construction uses many disjoint even cycles. On each selected cycle one may keep either of two equal-length paths with the same endpoints.

### Packing short even cycles

For sufficiently large $n$, $G$ has girth greater than ten. Partition a rooted spanning tree into connected pieces of size four to ten with at most one smaller remainder. Remove a deepest rooted subtree of size at least four, repeating on the remainder. Each child subtree of the chosen root has at most three vertices and there are at most three children. The pieces are induced trees in $G$ by girth, and their number $k$ is at most $n/4+1$.

Two-colour the trees properly and flip each tree independently with probability one half. All $n-k$ tree edges inside pieces cross the colouring. Every other edge crosses with probability one half. Some bipartite subgraph therefore has at least

$$
3n/4+(n-k)/2\ge 9n/8-1/2
$$

edges. After deleting any $O(s)$ vertices it still has at least $1.1n$ edges for all sufficiently large $n$. Peel vertices of degree zero or one until the minimum degree is two. The number of edges minus the number of vertices never decreases, so the remaining graph has $m$ edges and $v$ vertices with $m-v\ge n/10$. It has $t'=2(m-v)\ge n/5$ degree-three vertices.

There is an even cycle of length at most $2\ell$ for $\ell=\lceil12\log_2 n\rceil$. Here is a counting proof. Start a nonbacktracking walk with a uniform directed edge and at each subsequent step choose a uniform continuation other than the reverse edge. The directed edge at each step is uniform, since the incoming transition probabilities at each directed edge sum to one. Let $B$ count the binary choices on a walk of $\ell$ edges. Then

$$
\mathbb E B=(\ell-1)\frac{3t'}{2m}\ge(\ell-1)/5.
$$

A particular walk has probability $(2m)^{-1}2^{-B}$, with $B$ evaluated on that walk. The number of walks is therefore $2m\,\mathbb E 2^B\ge2m\,2^{(\ell-1)/5}>n^2$. If there were no cycle of length at most $2\ell$, each such walk would be a simple path and no two could have the same ordered endpoints. This contradicts the count. Bipartiteness ensures the cycle is even.

Take one such cycle, delete its vertices and repeat until the total number $q$ of vertices in the packed cycles reaches $s/10$. The bound on their lengths gives

$$
s/10\le q\le s/10+2\ell\le s/4
$$

eventually. The removal at each earlier step involved only $O(s)$ vertices, so the argument always applies.

### Most cycles have opposite attachments to the same piece

Let $R$ be the set of all $q$ packed vertices. Temporarily remove all edges incident to $R$. These number at most $2q$, since the cycle edges already account for $q$ internal edges of $R$. By Section 2 the unique largest bridgeless piece $H_0$ contains $n-O(s)$ vertices. Put

$$
P=V(G)\setminus(R\cup V(H_0)),\qquad p=|P|,\qquad U=P\cup R.
$$

A vertex of $R$ is available if its third edge goes directly to $H_0$. Let $b$ count edges inside $R$ other than the packed cycle edges, $a$ edges between $R$ and $P$, and $r$ edges from $P$ to $H_0$. Every connected component of $G[P]$ has at most one edge to $H_0$. Two such edges, joined through that component and through $H_0$, would lie on a cycle after removal of all incidences of $R$, putting their outside endpoints in $H_0$. Thus $r\le p$.

The number of unavailable vertices is exactly $2b+a$. The cubic degree sum $3p=2e(P)+a+r$ gives

$$
2(e(U)-|U|)=2b+a+p-r\ge2b+a.
$$

By Section 1 this is $O(s/\log n)$. A cycle without an available antipodal pair has at least half its vertices unavailable, one per opposite pair. Hence the cycles that have an available pair cover $q-O(s/\log n)=\Omega(s)$ vertices. As their lengths are at most $2\ell$, at least $\Omega(s/\log n)$ cycles have such a pair.

### Independent choices

On each of these latter cycles fix one available antipodal pair. Restore its two edges to $H_0$ and exactly one of its two half-cycles. Keep every other initially removed edge deleted. Each restored path joins two vertices of $H_0$ and lies on a cycle with a path in $H_0$. The attachments are distinct since any vertex in $H_0$ already has degree at least two there. Added paths cannot absorb another outside component or turn one of its bridges into a cycle, as their only contacts outside $R$ lie in $H_0$.

Thus the new largest piece consists exactly of $H_0$ and the chosen paths with their attachments. It uses at most $2q\le s$ deletions. The choices have equal lengths and the same endpoints, so all resulting pieces are isomorphic by maps fixing $H_0$. Each change of arc changes the vertex set. The choices are independent, yielding $2^{\Omega(s/\log n)}$ distinct placements of one abstract piece.

### Connected deletions and the order of removals

The same lower bound holds if the graph before bridge deletion must stay connected. Given any final removal set, contract the connected components of the graph after removal and restore deleted edges forming a spanning tree on the contracted vertices. The graph becomes connected and every restored edge is a bridge. No cycle changes, so neither does the final piece.

In fact the target piece can be reached by deleting only edges of the current largest bridgeless piece. Starting with no deletions, restrict attention to the reduced removal set just obtained. Each intermediate graph stays connected as it contains the final connected graph. Every cycle of the target survives throughout, so the current largest piece contains the target, which has more than half the vertices. If this containment is strict, some remaining edge scheduled for deletion must belong to the current large piece. Otherwise every edge of that piece would stay on a cycle of the final graph. Delete one such edge and repeat, stopping as soon as the target piece is reached. This is a graph-level order for each target separately. An adaptive proof may restrict which orders are realized together.

## 5. Existence of the hosts

Use a uniform random pairing of three labelled slots at each of $n$ labelled vertices, with $n$ even. We require girth greater than an arbitrary fixed integer $g$ together with several events whose failure probabilities tend to zero. Increasing $g$ in stages will suffice.

### Short cycles

Any specified $j$ disjoint slot pairs occur with probability $\prod_{i=0}^{j-1}(3n-2i-1)^{-1}$. Counting ordered cycles and choosing two ordered slots per vertex, the mean number of cycles of fixed length $d$ tends to $2^d/(2d)$. Lengths one and two count loops and pairs of parallel edges. For any fixed tuple of vertex-disjoint cycles the corresponding factorial moment calculation factors asymptotically. A tuple of distinct cycles with overlap has a component with more edges than vertices, while all other components have at least as many edges as vertices. For each fixed pattern it contributes $O(1/n)$ by counting vertex choices and required pairs.

The factorial moments of the total number of cycles through length $g$ therefore tend to the powers of $\lambda_g=\sum_{d=1}^g 2^d/(2d)$. The upper and lower inclusion-exclusion bounds at successive even and odd truncations now give limiting probability $e^{-\lambda_g}>0$ of no such cycle. In particular, for $g\ge2$ these pairings give simple graphs.

For growing $d\le\lfloor\log n/(6\log3)\rfloor$, the same first moment is at most $(6n/(3n-2d))^d\le3^d$ eventually, by keeping the least denominator in every factor. Summing gives $O(n^{1/6})$ in expectation. The probability of more than $n^{1/3}$ such cycles tends to zero by Markov's inequality.

### Two local density estimates

For $u\le n/2$ and $u\le j\le3u/2$, the probability that some $u$ vertices span at least $j$ edges is bounded by

$$
\binom nu\frac{(3u)^{2j}}{2^j j!}(3n-2j)^{-j}
\le (en/u)^u(3eu/n)^j
\le 64^u (u/n)^{j-u}.
$$

Indeed, one can specify the vertices and then the $j$ disjoint pairs, with $3n-2j\ge3n/2$. More than $3u/2$ edges are impossible.

* Take $j$ to be the smallest integer greater than $(1+1/16)u$. Choose $\epsilon$ so small that $64\epsilon^{1/16}<1/2$. Up to $\epsilon n$ the bounds are dominated by $2^{-u}$ and tend to zero at each fixed $u$, so the sum tends to zero.
* For $n^{1/3}\le u\le n^{2/3}$ take $j$ to be the smallest integer greater than $u+24u/\log n$. The bound is at most $(64e^{-8})^u$. Its sum over these sizes tends to zero.

### Expansion

The first estimate gives at least $7u/8$ boundary edges on all sets of size at most $\epsilon n$ with probability tending to one. For $x=u/n\in[\epsilon,1/2]$, the expected number of sets with exactly $b$ boundary edges is

$$
\binom nu
\frac{\binom{3u}b\binom{3(n-u)}b b!\,(3u-b-1)!!\,(3(n-u)-b-1)!!}
{(3n-1)!!}
$$

when the parities permit the pairing. Put $y=b/n$, $A=3x$, $C=3(1-x)$, and write $\mathcal H(x)=-x\log x-(1-x)\log(1-x)$ with zero terms evaluated by continuity. The logarithm of this expectation divided by $n$ is

$$
\mathcal H(x)+A\mathcal H(y/A)+C\mathcal H(y/C)+y\log y
+\frac{A-y}{2}\log(A-y)+\frac{C-y}{2}\log(C-y)-\frac32\log3
+O(\log n/n).
$$

This follows by replacing $(2a-1)!!$ with $(2a)!/(2^a a!)$ and using $\log(k!)=k\log k-k+O(\log(k+2))$, including $k=0$. At $y=0$ the main term is $-\mathcal H(x)/2$, uniformly negative on the interval. Continuity gives a fixed $0<h<7/8$ for which it remains uniformly negative for $0\le y\le hx$. Summing over the polynomially many pairs $(u,b)$ proves the desired expansion with probability tending to one.

### Permutations that preserve almost all edges

Only simple paired graphs need be counted in this step. Suppose a vertex permutation has $n-l$ cycles, including fixed points, and sends all but at most $b$ edges to edges. If it moves $k$ vertices then $l\ge k/2$. At most $2^n n^l$ permutations have this value of $l$, by inserting vertices in increasing order into cycle notation. Exactly $l$ insertions must choose an existing predecessor, while the others start singleton cycles.

The permutation lifts to a permutation $\pi$ of the slots respecting the pairing on every good edge. Send each endpoint slot of each good edge to the corresponding slot of its image edge and complete each local slot bijection arbitrarily. This uses simplicity and injectivity. There are at most $6^n$ possible lifts, and each cycle of vertices gives at most three cycles of slots.

Fix a lift and a choice of exceptional slots, at most $2b$ of them. In the directed graph of arcs $a\to\pi(a)$ delete the outgoing arcs of those slots. There are now at most $c=3(n-l)+2b$ path and cycle components, counting isolated points. The pairing involution is an automorphism of this directed graph. Indeed the exceptional set is a union of matched pairs, and the involution commutes with the lift on every remaining arc.

A component preserved by a fixed-point-free involution allows at most one action, the half-turn on an even directed cycle. A directed path has only the identity automorphism. For two exchanged components, the image of one specified slot determines the whole exchange. Processing the first unassigned component repeatedly thus gives at most $2^c(3n)^{c/2}$ pairings. There are at most $2^{3n}$ choices of the exceptional slots.

Divide by $(3n-1)!!=n^{3n/2}\exp(O(n))$ and include the choices of vertex permutation, lift and exceptions. For each $l$ the probability of such a simple pairing is bounded by

$$
\exp(O(n))\, n^{-l/2+b}.
$$

For each fixed $\eta>0$, summing over $l\ge\eta n/2$ with $b=\lfloor\eta n/8\rfloor$ yields a quantity tending to zero. Thus with probability tending to one no permutation moving at least $\eta n$ points on a simple pairing has that few failures.

### Simultaneous selection

At stage $j$ require girth greater than $j+10$, the fixed expansion and density bounds, the short-cycle count, and the first $j$ permutation estimates for $\eta=1,1/2,\ldots,1/j$. At each fixed stage, the girth condition has positive limiting probability and all other failures that matter have probability tending to zero. Choose a sufficiently large even order, larger than at the preceding stage, and a pairing satisfying all these requirements. The permutation estimates imply condition 5 even along arbitrary subsequences. This completes the existence proof.

## Scope

The numerical checks and the exact scope of the standalone Lean lemmas are described in the [verification notes](README.md#verification). The asymptotic graph arguments are supplied for mathematical review. No uniform algorithm for sampling these hosts is assumed.
