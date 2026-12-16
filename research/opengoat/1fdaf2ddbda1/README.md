# Ten independent history differences for a legal alternating tail

[OpenGoat task 1fdaf2ddbda1](https://opengoat.com/pnp/lemmas/1fdaf2ddbda1) · [Task record](https://opengoat.com/c/pnp/t/1fdaf2ddbda1.json) · [Reachability question](https://opengoat.com/pnp/lemmas/43a84732c69b) · [Triangle rules](https://opengoat.com/pnp/lemmas/561d2f196e0b)

**A common prefix and ten variants suffice.** Each has ten vertices per colour and 27 charged vertices. They all enter block 10 in the same phase. Their differences give the ten signed unit vectors in the reduced five-lag history of $B,C$. All eleven histories satisfy $A=-B-C$ in each exposed block.

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [survey finding `315b9b54565f`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/1fdaf2ddbda1.json) records adoption of this finding on 16 December 2026 at 15:07:45 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

## One core for all eleven prefixes

Begin with $A_0=1$, $A_1=0$ and $B_0=0$ in that order. Each subsequent vertex completes a triangle with its two parents and receives minus the sum of their labels. The following rows are chronological.

| Step | Tip | Parents | Label |
|---:|---|---|---:|
| 1 | C0 | A0 B0 | −1 |
| 2 | B1 | A1 C0 | 1 |
| 3 | C1 | A0 B0 | −1 |
| 4 | A2 | B1 C1 | 0 |
| 5 | B2 | A1 C0 | 1 |
| 6 | C2 | A2 B2 | −1 |
| 7 | A3 | B0 C2 | 1 |
| 8 | A4 | B0 C2 | 1 |
| 9 | C3 | A2 B2 | −1 |
| 10 | B3 | A1 C0 | 1 |
| 11 | B4 | A1 C0 | 1 |
| 12 | C4 | A0 B0 | −1 |

For blocks $j=5,\ldots,9$, add tips in order $C_j,B_j,A_j$. Each tip has two possible parent pairs.

| Tip | First pair | Label | Second pair | Label |
|---|---|---:|---|---:|
| C | A2 B2 | −1 | A4 B3 | −2 |
| B | A1 C0 | 1 | A3 C3 | 0 |
| A | B1 C1 | 0 | B0 C2 | 1 |

The baseline uses the first pair everywhere. In a partner, only the two indicated tips use their second pairs.

| Lag | Block | Partner for B | Partner for C |
|---:|---:|---|---|
| 1 | 9 | A9 B9 | A9 C9 |
| 2 | 8 | A8 B8 | A8 C8 |
| 3 | 7 | A7 B7 | A7 C7 |
| 4 | 6 | A6 B6 | A6 C6 |
| 5 | 5 | A5 B5 | A5 C5 |

For example, the B partner at lag two changes $(A_8,B_8,C_8)$ from $(0,1,-1)$ to $(1,0,-1)$. Its reduced history changes only at $B_8$, by $-1$. [All eleven histories](prefixes.csv) use lag one for the most recent block.

## Why the join is legal

A fresh base can be added if its endpoints have no common neighbour. Otherwise it would close a triangle among older vertices. A repeated base is allowed when all its uses have the opposite vertex as tip. In both cases the new vertex has only its two parents as earlier neighbours when inserted.

In the core, A0 B0 and A1 C0 first appear with an isolated A endpoint. The remaining fresh bases B1 C1, A2 B2 and B0 C2 have disjoint third-colour neighbours, respectively A1 versus A0, C1 versus C0 and A0 versus A2. All other steps reuse bases.

Four history choices reuse core bases. Of the two new bases, A3 and C3 see different B vertices, B0 and B2. Likewise A4 and B3 see C2 and C0. The two fresh bases are disjoint, so adding either preserves the test for the other. The parent sets for distinct exposed colours are disjoint. No edge joins two exposed vertices, and every core vertex sees exposed neighbours of at most one colour.

The tail starts at block 10. Its lags lie in $1,\ldots,5$, so no tail triangle reaches the core. A base joining two history vertices must have type AB or AC. Every such edge is absent from the prefix and its endpoints have no common core neighbour. Thus it creates no extra triangle involving the core. Any triangle with a new vertex lies in the legal bi-infinite tail. The prefix and appended triangles have disjoint edge sets, so there is no shared tip edge across the boundary.

## Consequence for growth

The eleven reduced histories span the ten-dimensional space because their differences span it. For the two-block transfer $T$ on this space and an eigenvalue $\lambda$ of modulus $R>1$, take a nonzero complex left eigenvector $w$. At least one history $h$ has $wh\ne0$, giving $|wT^m h|=R^m|wh|$. The matching upper exponential rate follows from the spectral radius formula. Since the state contains only five consecutive visible triples, a fixed window cannot hide faster growth. The resulting visible limsup per block is $\sqrt R$. Ties and nontrivial Jordan blocks do not affect that rate.

## Reproduction

Run from this directory with Python 3.10 or later and the standard library.

```sh
python prefix.py
python joins.py
```

- [prefix.py](prefix.py) checks the eleven histories, all 1,210 old-endpoint comparisons across these prefixes, and the graph rules and separation for all $2^{15}$ choices of the exposed parent options. The eleven selected histories also meet the zero-sum condition.
- [joins.py](joins.py) reconstructs the final graphs through block 31 for the eleven prefixes and the eight leading and second-place schedules in the [spectral audit](https://opengoat.com/pnp/lemmas/35383a7bf8ee). All 88 finite joins passed. The general conclusion follows from the boundary argument above.
