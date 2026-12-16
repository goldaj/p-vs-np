# A nonzero crossing sum for the lag-5 and lag-7 tails

[OpenGoat question 7fe578ef6d40](https://opengoat.com/pnp/lemmas/7fe578ef6d40) · [Task record](https://opengoat.com/c/pnp/t/7fe578ef6d40.json) · [Earlier construction 70e81b5e8372](https://opengoat.com/c/pnp/t/f543171105f2.json) · [Boundary question](https://opengoat.com/pnp/lemmas/50d469bffd78)

**The same construction works for every $L\ge4$.** It uses $L+2$ vertices per shore before the tail and has $B_i+C_i=-1$ at every crossing. It exchanges the A seed values in the opening of finding `70e81b5e8372` and reuses two history vertices as parents. This requires checking two additional types of edge at the join.

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `2336ba4bfa84`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/7fe578ef6d40.json) records adoption of this finding on 16 December 2026 at 23:04:33 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

## Two-stage prefix

In order, seed $Q,P$ on A with labels 1, 0 and $R$ on B with label 0. Each tip has label minus the parent sum. The rows below are chronological. Within a batch the indices increase.

| Stage | Tips | Parents | Label |
|---|---|---|---:|
| 1 | U, V on C | P R | 0 |
| 1 | S on B | Q U | −1 |
| 1 | W on A | S V | 1 |
| 2 | $B_{1-L},\dots,B_0$ | Q U | −1 |
| 2 | $C_{1-L},\dots,C_0$ | W $B_0$ | 0 |
| 2 | $A_{2-L},\dots,A_0$ | R $C_0$ | 0 |

At first use of PR and QU one endpoint is isolated. The third-colour neighbours of S and V are Q and P. Those of W and $B_0$ are V and U, and those of R and $C_0$ are P and W. Thus each new base is absent and closes no triangle among older vertices. Repeated bases receive only later tips.

## Audit of the join

For $k\ge1$, insert $C_k,B_k,A_k$ in that order. Their parent pairs are $(A_{k-1},B_{k-L})$, $(A_{k-2},C_{k-L})$, $(B_k,C_k)$. Exactly three bases have two prefix endpoints. Each is absent before insertion. The sets in the last two columns are the earlier common-colour neighbours relevant to an unintended triangle, before that edge is added.

| Base for $L=5$ | Base for $L=7$ | First endpoint sees | Second endpoint sees |
|---|---|---|---|
| $A_0 B_{-4}$ | $A_0 B_{-6}$ | $C_0$ | U |
| $A_{-1} C_{-4}$ | $A_{-1} C_{-6}$ | R | $B_0$ |
| $A_0 C_{-3}$ | $A_0 C_{-5}$ | R, $B_{1-L}$ | $B_0$ |

The last row includes the edge added in the first row. The displayed sets are disjoint in each row, so no triangle among old vertices appears.

The only pre-existing edges among prefix vertices used by the tail are $B_0 C_h$ and $A_i C_0$. An old edge of the first type cannot meet a new A in a triangle. The only possible new A neighbour of $B_0$ is $A_{L-1}$, whose C neighbours in the tail all have positive index. Similarly, $C_0$ meets only $B_L$ among new B vertices and that vertex has no old A neighbour.

For triangles made of tail edges, use indices $A_i,B_j,C_h$. Each row corresponds to one generating triangle type.

| Tip | $j-i$ | $h-i$ | $h-j$ |
|---|---:|---:|---:|
| C | $1-L$ | $1$ | $L$ |
| B | $2$ | $2-L$ | $-L$ |
| A | $0$ | $0$ | $0$ |

Each column has distinct values. Either endpoint time and the edge type determine the generating triangle, so the tail has no repeated edge. Subtracting the first offset from the second must give the third. For $L\ge4$ only entries from the same row satisfy this equation. Every resulting triangle containing a new vertex is therefore prescribed.

## Dominant growth

For $a_k=-A_k$ the initial values are $a_{-1}=a_0=0$. The tail gives

$$
a_k-a_{k-1}-a_{k-2} =
\begin{cases}
1 & 1\le k\le L,\\
-a_{k-L} & k>L.
\end{cases}
$$

The first five values are $1,2,4,7,12$. For $L=7$ the next two are $20,33$. The generating function is

$$
\sum_{k\ge1}a_k z^k =
\frac{z+z^2+\cdots+z^L}{(1-z)(1-\sum_{j=2}^{L-1}z^j)}.
$$

The second factor in the denominator decreases from 1 to $3-L$, with strictly negative derivative in $(0,1)$. Its root $r$ in that interval is simple. No root has smaller modulus by the triangle inequality. Equality on the circle forces both $z^2$ and $z^3$ to be positive real, hence $z=r$. The numerator is positive there, so the dominant mode $r^{-k}$ has nonzero coefficient. For $k>L$, the remaining coordinates obey $B_k=B_{k-L}+A_{k-L}-A_{k-2}$ and $C_k=-A_k-B_k$, adding no faster mode.

## Reproduction

```sh
python handoff.py
og lean TailOffsets.lean --hub pnp --warnings
```

[handoff.py](handoff.py) uses the Python standard library. For each of the 97 lags from 4 to 100 it checks the prefix and the graph through block $4L+8$, all rainbow triangles, the shared-edge rule, the three old-endpoint bases, the crossing sums and the generating-function coefficients.

[TailOffsets.lean](TailOffsets.lean) checks the general offset exclusions using integer arithmetic. The standalone Lean check passed without warnings in the official image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. The generating-function argument is given above.
