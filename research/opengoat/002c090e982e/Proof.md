# Exact peak for nested schedules on a cyclic band

For integers $r\ge4$ and $n\ge128(r-2)$ the least possible peak in [the retained two-scan problem](https://opengoat.com/pnp/lemmas/002c090e982e) is

$$\boxed{4r-6}.$$

At width nine on side 1,024 the answer is **30**. The schedule below has a half-size cut of 28. No order can keep every cut at 28. The distinction comes from a set of cells along the two scan boundaries. At a tight balanced cut those cells must all have the same colour. The first step into a smaller set there, in one of the two directions of time, costs two more.

This is a proposed mathematical proof. Sections 1–3 give the schedule and its upper bound. Sections 4–7 establish the lower bound. The supplementary checks cover specific parts of the argument.

## 1. Graph and notation

Use the cells $(i,j)$ with $0\le i,j<n$ and $(j-i)\bmod n<r$. Join consecutive retained cells in ordinary row order, and separately in ordinary column order. Keep the two edge labels distinct even when considering an unordered pair. Reversing the column scan preserves the cut. No scan has an edge from its last cell back to its first.

A schedule adds one vertex at a time. At each prefix mark its vertices black and the rest white. The cut counts edges whose endpoints differ in colour. Both scans have endpoints $(0,0)$ and $(n-1,n-1)$, so these two vertices have degree two and the others have degree four. Every cut is even. Adding a white vertex $v$ with $h$ black neighbours counted with multiplicity changes the cut by $\deg(v)-2h$.

Write $b=r-2$ and $k=2b$. Use negative indices modulo $n$ only for the following cells. Call their union the seam $S$.

| Name | Signed cell | Range |
|---|---|---|
| $L_j$ | $(0,j)$ | $0\le j<r$ |
| $B_x$ | $(-x,-1)$ | $1\le x\le r$ |
| $T_{x,y}$ | $(-x,y)$ | $x\ge1,\ y\ge0,\ x+y\le r-1$ |
| $E$ | $(-2,-2)$ | |
| $F$ | $(1,1)$ | |

These sets are disjoint. The remaining vertices are the ordinary part

$$D=\{(i,j):1\le i\le n-3,\ 2\le j\le n-2,\ 0\le j-i<r\}.$$

## 2. A decomposition into $k$ trails through the ordinary part

Orient edges inside $D$ toward increasing $i+j$. Ordinary horizontal and vertical steps go right and down. A change of row or column between two cells in $D$ goes **backwards** along its scan. The two forms of those directed jumps are

$$ (i,i)\longrightarrow(i-1,i+r-2),\qquad (i,i+r-1)\longrightarrow(i+r-2,i+r-2). $$

In both cases $i+j$ increases by $r-3>0$. No step increases the row index by more than $b$.

Direct the edges between $S$ and $D$ as in this table. It gives the complete list. In a wrap row the low columns come first, and in a wrap column the low rows come first. The break between the two runs accounts for the two lines involving $T$.

| From | To | Range | Scan |
|---|---|---|---|
| $L_j$ | $(1,j)$ | $2\le j\le r-1$ | column |
| $F$ | $(1,2)$ | | row |
| $T_{x,r-1-x}$ | $(r-1-x,r-1-x)$ | $1\le x\le r-3$ | column |
| $(n-x,n-2)$ | $B_x$ | $3\le x\le r$ | row |
| $(n-3,n-2)$ | $E$ | | column |
| $(n-x,n-x)$ | $T_{x,r-1-x}$ | $3\le x\le r-1$ | row |

For example, the low run of column $j<r-1$ ends at $(j,j)$ and the high run starts at $(n+j-r+1,j)$. In row $n-x$ with $1\le x<r$, the low run ends at column $r-1-x$ and the high run begins at column $n-x$. Endpoints lying entirely in $S$ do not enter the table.

There are $k$ entrances and $k$ exits. Every vertex of $D$ has two incoming and two outgoing incidences. At $0<j-i<r-1$ the ordinary directions give this directly, including the edges to the seam in the table. At $j=i$ the two column edges enter and the two row edges leave. At $j=i+r-1$ the two row edges enter and the two column edges leave.

Pair incoming with outgoing edges arbitrarily at each vertex of $D$. Strict increase of $i+j$ inside $D$ excludes cycles, so the edges incident with $D$ break up into $k$ edge-disjoint trails starting and ending in $S$. They can share vertices. Every trail starts in $D$ at row at most $r-2$ and leaves from row at least $n-r$.

**Crossing full strips.** Every such trail visits each strip of $r$ consecutive rows strictly between those starting and ending ranges. At the first step reaching the strip's initial row or higher, a jump of at most $r-2$ cannot skip the strip. Two disjoint ordered strips are visited in that order at their first visits.

## 3. Upper bound by an explicit order

First take $D$ by increasing $i+j$, breaking ties arbitrarily. Each trail has its internal vertices in increasing order and both seam endpoints still white. At any prefix its black vertices are an interval, so it contributes at most two cut edges. The seam contributes no internal crossing. After all of $D$ the cut is exactly $2k$.

Next take $S$ in lexicographic order of the signed coordinates in Section 1. This starts with $B_r$. It has just one earlier neighbour, in $D$, and raises the cut to $2k+2$. Every subsequent step has at least half the incident edges going to earlier vertices, as the following witnesses show.

- For $3\le x<r$, use $B_{x+1}$ and the row neighbour in $D$ at $B_x$. For $E$, use $B_r$ and its column neighbour in $D$. For $B_2$, use $B_3$ and $E$. The endpoint $B_1$ needs only $B_2$.
- At $T_{x,0}$ use $B_{x+1}$ and $T_{x+1,0}$ if $x<r-1$. At $x=r-1$ use $B_r$ and the row neighbour in $D$.
- At $T_{x,y}$ with $y>0$ and $x+y<r-1$, use $T_{x,y-1}$ and $T_{x+1,y}$. On $x+y=r-1$ with $y>0$, use $T_{x,y-1}$ and the row neighbour in $D$ for $x\ge3$, or $E$ for $x=2$, or $B_1$ for $x=1$.
- The endpoint $L_0$ needs only $T_{r-1,0}$. At $L_1$ use $L_0$ and $T_{1,0}$. At $L_j$ for $j\ge2$ use $L_{j-1}$ and $(1,j)$. Finally $F$ has all its neighbours earlier.

This proves peak $2k+2=4r-6$ for the proposed order. The upper bound itself only needs $n\ge4r$.

## 4. A balanced low cut gives two solid strips after local changes

Consider any colouring with $\lfloor nr/2\rfloor$ black cells and cut at most $2k=4b$. Call a row or column dirty if it contains both colours. Each dirty line costs at least one internal scan change. Each such change is charged to just one line, so the total number of dirty lines is at most $4b$.

We will make two disjoint strips monochromatic in opposite colours, without increasing the cut or touching $S$. We also keep track of the permitted changes. They will be needed again in Section 7.

### Choosing two windows

For each colour there are at least $\lfloor n/2\rfloor-4b$ whole rows of that colour, by counting its cells outside the dirty rows. Restrict possible start rows $a$ to $r\le a\le n-7r$, losing at most $8r$ choices. Inspect

$$ I_a=[a,a+5r)\quad\text{in rows},\qquad J_a=[a,a+6r)\quad\text{in columns}. $$

A start is bad if these two intervals together contain at least $r-1$ dirty lines. Each dirty line is inspected at most $6r$ times. Thus the number of bad starts is at most

$$\frac{6r\cdot4b}{r-1}\le32b.$$

For each colour there are at least $64b-4b-8r-32b=28b-8r\ge6r$ good starts whose initial row is wholly that colour. Here we used $n\ge128b$ and $r\ge4$. Choose the least of the two colours' good monochromatic starts, then the greatest good monochromatic start of the other colour. Their distance is at least $6r$, since all the latter colour's starts are strictly later. Their windows are disjoint.

### Filling the centre of one window

Fix such a start. Let $h$ and $c$ count the dirty rows in $I_a$ and dirty columns in $J_a$. Then $h+c\le r-2$. Consecutive monochromatic rows within $I_a$, skipping dirty rows, have distance at most $h+1$. They share at least $r-h-1>c$ columns, all in $J_a$, so a monochromatic column forces their colours to agree. All monochromatic rows of this window therefore have the start colour.

In rows $[a+r,a+4r)$ any cell of the opposite colour lies on an initially dirty row **and** an initially dirty column. Indeed, all $r$ rows of its column lie in $I_a$, and at least one is monochromatic in the start colour. These windows are away from wrap rows and columns.

Within those middle rows, repeatedly change an opposite cell to the start colour if at least two of its four neighbours already have that colour. Stop when no such cell remains. Each change has nonpositive cost. A surviving opposite cell in rows $[a+2r,a+3r)$ would give the following path of opposite cells.

- At offset $d=j-i>0$, the left and lower neighbours have offset $d-1$. At least one must still be opposite, so a walk can descend to offset 0.
- At $d<r-1$, the right and upper neighbours have offset $d+1$. At least one must still be opposite, so a walk can ascend to offset $r-1$.

Each walk stays in the allowed middle rows since it takes at most $r-1$ steps from the centre. Reverse the first walk and concatenate the two. The resulting path increases the offset by one at every step. Each step uses either a new row or a new column since the row indices never increase and the column indices never decrease. Counting the first row and column, the path meets $r+1$ distinct dirty lines. This contradicts $h+c\le r-2$.

Thus both central strips become solid, each with $r$ consecutive rows. The filling operations for the two colours take place far apart. They have no common cell or edge between them. Each sequence can also be performed on its own.

**Persistence.** If the colour of one strip later occupies a superset of its original cells, repeat that strip's changes in their recorded order, skipping vertices that already have that colour. At every step the current colour contains the corresponding earlier set, so every unchanged test of two neighbours still succeeds. The strip becomes solid again without increasing the new cut. The same holds for the other colour in reverse time.

## 5. Equality forces a monochromatic seam

Work in the modified colouring from Section 4. Every trail in Section 2 contains a visit to the earlier solid strip and a subsequent visit to the later one. Their colours differ. We now connect the two banks of the seam. Call the $k$ seam vertices in the first three lines of the table **starts** and the $k$ seam vertices in the last three lines **ends**. A vertex can occur in both roles.

Use the following edge-disjoint paths inside $S$, listed from starts to ends.

1. For $2\le j\le r-1$, start at $L_j$. For $x=1,\ldots,j-1$ append $T_{x,j-x}$ and then $T_{x,j-x-1}$. Append $B_j$. For $j=2$ only, continue through $B_3,B_4,\ldots,B_r$ and finally $T_{r-1,0}$.
2. Use $T_{1,r-2},B_1,B_2,E,B_r$.
3. If $r\ge5$, use $F,T_{r-2,1}$ and $T_{2,r-3},E$. If $r=4$, use $F,T_{2,1},E$ as one path.
4. For $3\le x\le r-3$, use the length-zero path at $T_{x,r-1-x}$, joining its two incident external tags.

Here is a direct edge check. The stairs in item 1 use horizontal edges in $T$ at offsets $j,j-1$, descending from $j$ to $j-1$ in a single row, and vertical edges returning to $j$ in the next row of the staircase. The larger offset and the two endpoints identify the step. Different $j$ cannot use the same edge. The first step is the column jump from $T_{1,j-1}$ to $L_j$ read backwards. The step to $B_j$ is a row change from column $n-1$ to 0 read backwards. The continuation uses consecutive $B$ cells in column $n-1$ and the remaining row change at $B_r$. Item 2 uses the row join to $B_1$, the unused $B_1B_2$ column edge, the horizontal edge to $E$ and the column change $EB_r$. Item 3 uses the break between the two runs in column 1 and in row $n-2$. None of these edges coincide. The starts and ends of the list are exactly the two banks in the table, once each.

For each ordinary trail, retain the segment between its two chosen visits. This gives $k$ edge-disjoint walks between opposite colours. Join the suffix after the second visit to a reversed seam path and then to the corresponding prefix up to the first visit of another trail. This gives another $k$ walks in the opposite direction. These walks use disjoint tagged edges even when two walks share a vertex.

The cut is therefore at least $2k$. By assumption it is exactly $2k$. Each walk changes colour exactly once, and all unused edges are monochromatic. In particular every seam path has at most one colour change.

- All the $L_j$, $F$ and $T_{x,0}$ are connected by unused edges. Use the row of $L_j$, the row change from $L_{r-1}$ to $F$, the column change from $T_{1,0}$ to $L_1$, and the vertical chain of $T_{x,0}$.
- Each staircase from $L_j$ to $T_{j-1,0}$ has endpoints of that colour, so it is monochromatic. These staircases cover the triangle. The continuation of the $j=2$ path ending at $T_{r-1,0}$ also forces $B_2,\ldots,B_r$.
- Both endpoints of the path in item 2 are now forced, giving the same colour at $B_1$ and $E$.

This proves that **all of $S$ has one colour**. No modification in Section 4 touched $S$, so the same is true at the original balanced prefix.

## 6. A smaller set that cannot be entered at equality

Retain the set

$$K=S\setminus\{T_{x,y}:x\ge3,\ y\ge2\}.$$

Two properties are needed.

**Separation from a solid strip.** The $k$ ordinary trails can each be extended at both ends to $K$ with no repeated edge. An endpoint outside $K$ is a diagonal vertex $T_{x,y}$ with $x+y=r-1$, $x\ge3$ and $y\ge2$. It has two external tags. From one, decrease $x$ to 2 along its column, and from the other decrease $y$ to 1 along its row. The columns for distinct such vertices differ, and so do the rows. A vertical and a horizontal extension cannot reuse an edge. This packing is used separately from Section 5.

Consequently, if $K$ is all white and any one of the indicated interior strips is solid black, the cut is at least $2k$. Each extended trail has two white ends and meets black. The colours can be exchanged.

**First entry.** Each degree-four member of $K$ has at most one neighbour outside $K$, and each degree-two member has none. To check the count, first consider $L_j,B_x,E,F$. Their external edges are given by the table in Section 2, at most one per vertex. Their remaining neighbours are also in $K$, including the two neighbours of each scan endpoint. For a triangle cell of $K$ below the diagonal $x+y=r-1$, only a step from $x=2$ to 3 with $y\ge2$ or a step from $y=1$ to 2 with $x\ge3$ can leave $K$. Those cases are disjoint. On the diagonal, the two steps that decrease a coordinate stay in $K$ or reach a lip of the seam. The external incidences there are at most one for $x\le2$ or $y\le1$, by the same table.

Hence a first black vertex added to an all-white $K$ increases the cut by at least two, even if everything outside $K$ is already black.

## 7. The nested lower bound

Suppose every prefix had cut below $2k+2$. Evenness gives cut at most $2k$. At the balanced prefix, Sections 4 and 5 give a monochromatic seam.

If the seam is white, go forward until the first black vertex enters $K$. Immediately before that step, the black cells contain all the black cells of the balanced prefix. By persistence the black strip can be made solid at no increase in cut, still leaving $K$ white. Section 6 forces cost at least $2k$ after filling, hence at least $2k$ before filling. The actual next addition to $K$ costs at least two more. This contradicts the assumed peak.

If the seam is black, read the order backwards from that cut, growing white. The white strip has the same persistence property, and the same contradiction follows at the first white entry to $K$. Reversing time here exchanges the two colour classes of a cut without changing its size.

This proves the lower bound $2k+2$ and completes the result.

## Free copies in the original scans

The [earlier formulation](https://opengoat.com/pnp/lemmas/4bae23662a42) also has independent non-band copies. Restricting either full scan to its retained cells gives a lower bound, since opposite colours at the ends of each gap require a change somewhere in the gap.

Conversely, both full scans start and end at retained cells. For each gap, immediately after the first of its two retained endpoints is scheduled, schedule the free copies in that gap consecutively from that endpoint toward the other one. There is exactly one transition in the gap throughout this operation and until the second endpoint is added. Before the first endpoint and after the second, there are none. Each free copy occurs in a single gap of a single scan. These insertions preserve the peak, so the same value applies when the non-band copies can be ordered independently.
