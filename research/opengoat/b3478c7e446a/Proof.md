# Exact peak for cyclic bands at every width up to half the side

[OpenGoat survey b3478c7e446a](https://opengoat.com/pnp/lemmas/b3478c7e446a) asks about the regimes left by the [earlier large-side proof](https://opengoat.com/pnp/lemmas/002c090e982e). Here is a new lower bound argument using a partition of the two scans into cycles. It works at both $n=2r$ and $n=4r$, and throughout the range in the [original question](https://opengoat.com/pnp/lemmas/4bae23662a42).

## Result

Let $2\le r\le n/2$. For the two scans on the cyclic band the proposed exact minimum peak is

$$
\boxed{\begin{cases}
4 & r=2,\\
4r-6 & r\ge3.
\end{cases}}
$$

In particular widths 2 and 3 give **4 and 6**. At width 9 the value is 30 from side 18 onward.

Use zero-based indices. Retain the cells $(i,j)$ with $(j-i)\bmod n<r$. Join consecutive retained cells in row order, and separately in column order. Count tagged edge occurrences, so two edges between the same cells may both count. There is no last-to-first edge. Reversing the column order does not change any cut. A schedule turns the cells black one by one. The cost of a prefix is the number of edges between black and white.

Sections 1–3 prove the lower bound for $r\ge3$. The [standalone Lean file](BandCycles.lean) proves the key mixed-cycle bound on the actual coordinates. Sections 4–5 give explicit orders. Section 6 transfers the result to the original scans with free copies.

## 1. Partition at the diagonal

Put $m=n-1$ and $b=r-2$. For now $b\ge1$ and $m\ge2b+3$. Let $d_i=(i,i)$ and $t_i=(i,i+1)$. For every $0\le i<m$ form two cycles.

* $R_i$ follows the row scan from $t_i$ to $d_{i+1}$ and closes by the **column** edge $d_{i+1}t_i$.
* $C_i$ follows the column scan from $d_i$ to $t_i$ and closes by the **row** edge $t_i d_i$.

The required short edges exist since the two cells are consecutive in their physical row or column. The row scan between consecutive diagonal cells consists of the edge $d_i t_i$ and the path used by $R_i$. The column scan between the same diagonal cells consists of the path used by $C_i$ and the edge $t_i d_{i+1}$. These descriptions partition **all** tagged edges. Every cell belongs to at most one row cycle and at most one column cycle.

For the cyclic wrap it is important to use exactly these paths. The row cycle $R_i$ contains the retained cells strictly to the right of $d_i$ in row $i$, and those up to and including $d_{i+1}$ in row $i+1$. The column cycle $C_j$ contains those at or below $d_j$ in column $j$, and those strictly above $d_{j+1}$ in column $j+1$.

The following intersections suffice.

| Indices | Shared cell |
|---|---|
| $i\le j\le i+b$ | $(i,j+1)$ |
| $j<i$ and $m+j\le i+b+1$ | $(i+1,j)$ |

For the first row the column offset in the grid is $j+1-i\le b+1$. For the second it is $n+j-i-1=m+j-i\le b+1$ modulo $n$. The extra step allowed in the second row will pin both extreme indices at equality.

A cycle is pure black, pure white, or mixed. Each mixed cycle has at least two transitions around it, since it must both enter and leave the black set. Thus a schedule with every cut at most $4b$ can have at most $2b$ mixed cycles at each prefix. We show that this is impossible.

## 2. A gap that avoids both extremes at equality

Take nonempty sets $I$ of pure row cycles of one colour and $Z$ of pure column cycles of the opposite colour. Identify cycles with their indices in $\{0,\ldots,m-1\}$. No pair in $I\times Z$ can satisfy either intersection condition. In particular $I$ and $Z$ are disjoint.

We claim

$$
|I|+|Z|+b\le m,
\qquad\text{with equality only if }\{0,m-1\}\subseteq I\cup Z.
$$

If some $j\in Z$ has an index of $I$ at or before it, let $u$ be the last such index. The first intersection condition gives $u+b<j$. All $b$ indices $u+1,\ldots,u+b$ miss $I$ by maximality and miss $Z$ by the same intersection condition. They lie strictly between 0 and $m-1$. At equality these are the only missing indices.

Otherwise every index of $I$ exceeds every index of $Z$. Put $u=\max I$ and $z=\min Z$. The second intersection condition gives $m+z>u+b+1$. Both sets lie in $[z,u]$, so $|I|+|Z|\le u-z+1<m-b$. This case cannot give equality.

## 3. A forced prefix

Write $B_R,W_R,B_C,W_C$ for the four sets of pure cycles. Suppose there are never more than $2b$ mixed cycles.

**When all four sets are nonempty**, apply the gap bound to $(B_R,W_C)$ and $(W_R,B_C)$. There are at least $2m-2b$ pure cycles, so both inequalities are equalities. At either extreme index $i=0,m-1$ we have

$$
i\in B_R\cup W_C,\qquad i\in W_R\cup B_C.
$$

A cycle cannot have both colours. Consequently $R_i$ and $C_i$ are both pure of the same colour. The edge of the incidence graph between $R_{m-1}$ and $C_0$ is witnessed by the cell $(m,0)$. Hence **all four extreme cycles have the same colour**.

**Before both families have a pure black cycle**, each family has at least $m-2b\ge3$ white cycles. Here are the details. If $B_R$ is empty then $|W_R|\ge m-2b$ by the mixed budget. If $B_C$ is also empty, the same count works for $W_C$. Otherwise $|W_R|+|B_C|\le m-b$ by the gap bound, leaving $|W_C|\ge m-b$. Exchanging row and column roles in the count uses the other opposite pair.

Now take the first prefix with a pure black cycle in each family. A single cell can affect at most one cycle per family. Both families still have a pure white cycle and at least one family has just one pure black cycle. The four extreme cycles must therefore all be white.

They stay white. At the next step each family retains at least one of its two white extremes. Its black cycles persist. All four sets are again nonempty, so the extreme cycles must again agree, and the survivors force white. This inductive conclusion contradicts the all-black finish.

Some prefix therefore has at least $2b+1$ mixed cycles and costs at least $4b+2=4r-6$. No balanced-prefix or long-window hypothesis is needed.

## 4. Explicit orders at widths 2 and 3

### Width 2

Use the row order and denote its ranks by $0,\ldots,N-1$ with $N=2n$. Column order on these ranks is

$$
0,\ N-2,\ 1,\ 2,\ \ldots,\ N-3,\ N-1.
$$

At every proper nonempty prefix the row scan costs one. The column scan costs one for the first and last proper prefixes and three for all other proper nonempty prefixes. The peak is four.

Conversely, an interior cell first already costs four. If an endpoint comes first, its two neighbours are distinct and the other endpoint is not one of them. Adding the second endpoint gives four. Adding an interior vertex costs at least two more than the initial two. This forces the claimed peak.

### Width 3

Use zero-based ranks in row order and put $N=3n$. Schedule

$$
4,\ldots,N-7,\quad
N-5,\ N-4,\ N-6,\ N-1,\ N-3,\ N-2,\ 0,\ 1,\ 2,\ 3 .
$$

For verification, the first two column runs in row ranks are $(0,N-6,N-3)$ and $(1,3,N-2)$. Columns $j=2,\ldots,n-2$ give $(3j-4,3j-2,3j)$, except that column $n-2$ ends at $N-5$ instead of $N-6$. The last column is $(N-7,N-4,N-1)$. These lists give the following prefix costs.

* Through the initial interval the cost is six after a rank congruent to two modulo three and four otherwise. In particular rank 4 starts at four. Each pair of ranks $3j-1,3j$ inside this interval has two parallel edges between them. The first increases the cost by two and the second decreases it by two.
* The ten final costs are $6,6,6,6,6,6,6,6,4,0$.

Thus six is attainable. Section 3 with $b=1$ makes it unavoidable.

## 5. Upper bound for all $r\ge4$ with $n\ge2r$

Use the order from [our earlier proof](https://github.com/goldaj/p-vs-np/blob/e9d15e235f82a87de5e0a3ff04e469d7a4f52e81/research/opengoat/002c090e982e/Proof.md). The following direct count extends its range.

Take the ordinary part first, sorted by increasing $i+j$, with any order inside ties.

$$
D=\{(i,j):1\le i\le n-3,\ 2\le j\le n-2,\ 0\le j-i<r\}.
$$

Every vertex of $D$ has degree four. Adding a cell of degree $d$ with $a$ already black incidences changes the cost by $d-2a$. In $D$ there are at most two earlier incidences.

* At offsets $1,\ldots,r-2$ only the left and upper neighbours can be earlier.
* On the diagonal, the two row neighbours either come later or are outside $D$. The row jump to $(i-1,i+r-2)$ increases the coordinate sum by $r-3>0$ whenever it is inside $D$.
* At offset $r-1$, the two column neighbours either come later or are outside $D$. The column jump from $(i,i+r-1)$ to $(i+r-2,i+r-2)$ again increases the sum by $r-3$ whenever it is inside $D$.

The cut never decreases while filling $D$. At its completion, rows 1 through $n-r$ give a single run in the row scan. Each of the $r-3$ rows $n-r+1,\ldots,n-3$ gives one further run. Each such row has a low wrap segment outside $D$ and ends at column $n-1$ outside $D$. There are $b$ runs away from both endpoints. Reflecting $(i,j)$ to $(n-1-j,n-1-i)$ preserves $D$ and exchanges the two scans up to reversal. Hence the cost is exactly $4b$.

The remaining cells use signed coordinates, read modulo $n$ only after sorting. Process them in lexicographic order of the signed pairs in the table.

| Name | Signed pair | Range |
|---|---|---|
| $L_j$ | $(0,j)$ | $0\le j<r$ |
| $B_x$ | $(-x,-1)$ | $1\le x\le r$ |
| $T_{x,y}$ | $(-x,y)$ | $x\ge1,\ y\ge0,\ x+y\le r-1$ |
| $E$ | $(-2,-2)$ | |
| $F$ | $(1,1)$ | |

These are disjoint and exhaust the complement of $D$ for $n\ge2r$. The first is $B_r$, which has one earlier neighbour, the row neighbour in $D$. This raises the cost by two. Every later cell has at least half of its incidences going to earlier cells, as verified below.

* For $3\le x<r$, $B_x$ uses $B_{x+1}$ and its row neighbour in $D$. Cell $E$ uses $B_r$ and its column neighbour in $D$. Cell $B_2$ uses $B_3$ and $E$. The endpoint $B_1$ needs only $B_2$.
* For $x<r-1$, $T_{x,0}$ uses $B_{x+1}$ and $T_{x+1,0}$. Cell $T_{r-1,0}$ uses $B_r$ and its row neighbour in $D$.
* For $y>0$ and $x+y<r-1$, use $T_{x,y-1}$ and $T_{x+1,y}$. When $y>0$ and $x+y=r-1$, use $T_{x,y-1}$ and the next cell along the row. That cell is in $D$ for $x\ge3$, is $E$ for $x=2$ and is $B_1$ for $x=1$.
* The endpoint $L_0$ needs only $T_{r-1,0}$. Cell $L_1$ uses $L_0$ and $T_{1,0}$. For $j\ge2$, $L_j$ uses $L_{j-1}$ and $(1,j)$. Cell $F$ is last.

The resulting peak is $4b+2$ throughout the specified range.

## 6. Free copies and the earlier window bound

For the version with independent non-band copies, both full scans have retained endpoints. Each interval between consecutive retained cells of opposite colour must have a transition. This gives the retained problem as a lower bound. Conversely, when the first endpoint of a gap is scheduled, fill the free copies in that gap consecutively from that side before scheduling the next retained cell. There is exactly one transition across the gap until its other endpoint is scheduled. Filling multiple gaps in sequence works because their free copies are independent. This lifts the retained order with the same peak.

The earlier argument used a guaranteed whole-row count $\lfloor n/2\rfloor-4(r-2)$ and required a window start $r\le a\le n-7r$. At $n=2r$ or $4r$ the interval of starts is empty. The cycle count above avoids both the window choice and the subsequent filling step.
