# Every cut change in the cyclic band schedule

[OpenGoat question 149d9efeb9b1](https://opengoat.com/pnp/lemmas/149d9efeb9b1) · [Task record](https://opengoat.com/c/pnp/t/149d9efeb9b1.json) · [Lean proof](BandRise.lean) · [Independent check](check_rises.py)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

OpenGoat published [finding `0246600b2a15`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/149d9efeb9b1.json) records adoption of this finding on 16 December 2026 at 20:47:40 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

## Result

Let $r\ge4$ and $n\ge2r$. On the two retained scans, the order below has peak **$4r-6$**. Its cut rises to $4r-8$ during the first part, goes up by two on the first seam vertex and never goes up again. We give **all** increases and decreases, including the endpoints and row and column joins.

[Our previous argument](https://github.com/goldaj/p-vs-np/blob/96e9613175860de6b818d6fc482669b931cc9f3c/research/opengoat/b3478c7e446a/Proof.md) used runs and counted enough earlier neighbours on the seam. Here an edge calculation gives the exact increments. The new Lean theorem `BandRise.upper` works on the two literal sorted lists and every prefix length. The only parameter hypotheses are $2r\le n$ and $4\le r$.

## Permutation

Retain exactly the cells $(i,j)$ with $0\le i,j<n$ and $(j-i)\bmod n<r$. Both scans run forwards for the calculation. Reversing the column scan preserves all its unoriented adjacencies. Every edge retains its scan label.

1. Sort $D$ by $(i+j,i)$, where
   $$D=\{(i,j):1\le i\le n-3,\ 2\le j\le n-2,\ 0\le j-i<r\}.$$
2. For $x=r,r-1,\ldots,1$, take the following columns in row $n-x$, in this order.
   * If $x=2$, take $n-2$.
   * Take $n-1$.
   * Take $0,\ldots,r-1-x$, empty if $x=r$.
3. Take $(0,0),\ldots,(0,r-1)$ and finish at $(1,1)$.

Every wrapped cell occurs once in step 2. Among the ordinary cells, those excluded from $D$ consist of row zero, the last column, and the two cells $(1,1)$ and $(n-2,n-2)$. This proves disjointness and coverage. Within the complement of $D$, the comparison in `Before` is the cyclic row order starting at 2 followed by the cyclic column order starting at $n-2$. Rows $2,\ldots,n-r-1$ contain no seam vertices. This gives exactly steps 2 and 3.

## Count the backward edges

When a cell enters, an edge to a later neighbour contributes $+1$ to the change, and an edge to an earlier one contributes $-1$. Start with each scan edge $u\to v$ priced as if $u$ came first. Its two contributions are then $+1,-1$. The baseline over both complete paths is $+2$ at $(0,0)$ and $-2$ at $(n-1,n-1)$, zero elsewhere. Every edge that runs backward in the schedule adds a correction of $-2$ at its tail and $+2$ at its head.

Here is the complete list. Each interval in the table includes its stated endpoints.

| Scan | Tail | Head | Range |
|---|---|---|---|
| Row | $(1,1)$ | $(1,2)$ | One edge |
| Row | $(i,i+r-1)$ | $(i+1,i+1)$ | $1\le i\le n-r-1$ |
| Row | $(i,i+r-1-n)$ | $(i,i)$ | $n-r+1\le i\le n-1$ |
| Column | $(j,j)$ | $(n-r+1+j,j)$ | $j=0,1$ |
| Column | $(0,j)$ | $(1,j)$ | $2\le j\le r-1$ |
| Column | $(j,j)$ | $(j-r+2,j+1)$ | $r-1\le j\le n-2$ |

To check completeness, split each line into its ordinary interval and its possible wrapped interval.

* In a row, horizontal unit steps are forward except at $(1,1)$. A jump from the low wrapped interval to the diagonal is backward. The diagonal is already in $D$ or is one of the late rows' high columns, scheduled before the low interval. The join out of row zero goes to the last scheduled cell. For joins out of rows $1,\ldots,n-r-1$, both cells are in $D$ and the sum falls by $r-3>0$. Starting at row $n-r$, every inter-row join is from column $n-1$ to column zero in the next seam row, hence forward.
* In a column the only backward unit steps go from row zero to $D$. A jump from the diagonal to a high wrapped row exists for $j=0,\ldots,r-2$. It runs backward at 0 and 1 and forward elsewhere. The joins out of these same columns go from row $n-1$ to row zero, always forward. The other column joins have the last form in the table. Through $j=n-3$ they stay in $D$ and the sum falls by $r-3$. The final such join goes from $(n-2,n-2)$ to the very first seam cell.

## Exact changes

Add the following contributions. The two rows that include $(1,2)$ both apply.

| Vertex | Range | Increment |
|---|---|---:|
| $(1,j)$ | $2\le j<r$ | $+2$ |
| $(1,2)$ | Extra | $+2$ |
| $(i,i)$ | $2\le i\le r-2$ | $+2$ |
| $(n-r,n-1)$ | First seam cell | $+2$ |
| $(0,j)$ | $2\le j<r$ | $-2$ |
| $(n-r+1+j,j)$ | $2\le j\le r-2$ | $-2$ |
| $(1,1)$ | Final cell | $-4$ |

All unlisted changes vanish. For example, each ordinary end-of-row backward tail is also a backward column head. The last column contributes one further head at $(n-r,n-1)$. Diagonal heads from index $r-1$ through $n-2$ cancel column tails. The final diagonal head cancels the last endpoint's baseline, and the first endpoint's baseline cancels the first column jump. Wrapped row tails at columns zero and one cancel the two early column jump heads.

The rises in $D$ sum to $2((r-2)+1+(r-3))=4r-8$. The first seam vertex adds two. Both negative families and the final $-4$ lie entirely in the seam. They sum to $-(4r-6)$, as required for the full prefix.

The first negative step is $(n-r+3,2)$. In the preceding rows $x=r,r-1,r-2$ there are $1+2+3$ scheduled seam entries before counting the exceptional $(n-2,n-2)$. Row $x=r-3$ contributes three more before column 2. The exceptional entry precedes that column exactly at widths 4 and 5. Thus exactly **ten retained prefixes** have maximum cost for widths 4 and 5, and **nine** do at every larger width.

## Free copies

In each full scan, the endpoints are retained. For a gap between retained endpoints, schedule its separate free copies from the first scheduled endpoint outwards immediately after that endpoint. At this time the opposite endpoint is untouched. Each free step moves the single crossing in the gap one position and leaves the cost unchanged. Different gaps have disjoint free copies. This gives a full schedule with the same peak, also with the column scan reversed.

## Reproduce the checks

```sh
og lean BandRise.lean --hub pnp --warnings
python3 check_rises.py
```

The local Lean check passed with no warnings on the OpenGoat P vs NP image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. The file's SHA-256 digest is `e84bfa1aec505e4c0aa5e59a768ddf52a859d6b22d871ced3af7e921cd12e685`. This question uses adoption.

For a short review, start at [`upper`](BandRise.lean#L747). The main intermediate steps are as follows.

* [`literal_bound`](BandRise.lean#L720) gives the sharper $4r-8+2[B_r\text{ already scheduled}]$ for any prefix. [`sorted_scan`](BandRise.lean#L593) and the [adjacency proof](BandRise.lean#L458) derive the path hypotheses from sorted lists of the filtered square.
* [`prefix_cost`](BandRise.lean#L268) expresses the actual joint cost as a sum of the scheduled vertices' changes. [`signed_change`](BandRise.lean#L253) proves the table above. [`charges`](BandRise.lean#L332) bounds each positive family by its own index range.
* [`first_seam`, `jump` and `later`](BandRise.lean#L396) identify the first seam vertex, its increment and the sign of every later increment.

The Lean scope is the retained upper bound. The free-copy extension, the matching lower bound from the earlier work and the count of maximizing prefixes have separate mathematical arguments.

For each requested case the Python check recomputes every retained cut directly, then verifies the lifted schedule. The last two columns count all individual steps including free copies.

| Width | Peak in $D$ | Peak at $n=2r$ | Peak at $n=2r+1$ | Steps at $2r$ | Steps at $2r+1$ |
|---:|---:|---:|---:|---:|---:|
| 4 | 8 | 10 | 10 | 96 | 126 |
| 5 | 12 | 14 | 14 | 150 | 187 |
| 6 | 16 | 18 | 18 | 216 | 260 |
| 7 | 20 | 22 | 22 | 294 | 345 |
| 8 | 24 | 26 | 26 | 384 | 442 |

Across 266 grids the script checks the exact set of backward edges, every increment, all maximizing retained prefixes, and the lifted increments on 1,189,911 full prefixes including the empty ones. The full construction has $2n^2-nr$ steps.
