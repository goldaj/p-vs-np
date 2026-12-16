# Four obstructions to a common scan

[OpenGoat survey 08e200fe4597](https://opengoat.com/pnp/lemmas/08e200fe4597) · [Task record](https://opengoat.com/c/pnp/t/08e200fe4597.json) · [Enumeration](check_stalls.py) · [Lean lower bound](CommonScan.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat recorded finding `21d644777e47` on 16 December 2026. A decision is pending at this snapshot.

## Two deletions are necessary and sufficient

A nonempty set is **stalled** if each vertex has two incident triples inside the set in a single code. The code can vary with the vertex. No scan can remove the first vertex of such a set. Conversely, an incomplete scan with no eligible vertex leaves a stall. Thus successful deletion sets are exactly the transversals of the minimal stalls.

Number the vertices by $A_i=i$, $B_j=7+j$, $C_k=14+k$. Bit $v$ of each hexadecimal mask denotes vertex $v$. The four sets below are minimal stalls. [The HIT tables and code order](https://opengoat.com/pnp/lemmas/62eaa945e962) use zero-based pairs. The code numbers here start at one.

| Set | Code | Triples to use, taking the first two through each vertex | Exceptions |
|---|---:|---|---|
| `03f378` | 10 | 353 361 452 460 513 520 611 622 | None |
| `08ec9d` | 1 | 035 230 241 305 361 405 460 | Code 13 gives 035 and 045 at 0, and 045 and 241 at 11 |
| `1c66b5` | 2 | 026 035 064 206 230 405 460 504 520 | None |
| `1e99ed` | 13 | 016 045 054 206 241 305 353 504 513 611 | Code 1 gives 604 and 611 at 6 |

The running intersections after rows two to four are `00e018`, `006010`, `000000`. No singleton meets all four sets. Deleting vertices 0 and 3 permits the following scan even in the union of the systems.

```text
1 10 11 2 12 13 4 14 9 15 6 7 5 8 16 17 18 19 20
```

## Exhaustive enumeration

The Python check stores the membership predicate for each vertex as a bit vector indexed by all $2^{21}$ subsets. For each vertex it takes the union of the tests for pairs of incident triples that occur together in a code. Intersect the resulting conditions for all present vertices, exclude the empty subset and discard strict supersets of stalls.

An independent search peels all eligible vertices in increasing order and then branches by deleting each remaining vertex separately. Each stall inside a search state survives the peeling step. Each proper substall omits at least one branch vertex. This accounts for all stalls, and the nonempty cores with no nonempty child give exactly the minima.

Both searches yield 99 nonempty stalls and 28 minimal ones. Among the 28, no subfamily of three or fewer has empty intersection. Exactly 43 subfamilies of four do. The script prints all minimal masks and all 26 winning pairs, and checks all 210 pairs by direct peeling.

## Why the union also works here

Of all pairs of distinct incident triples in the union, the only pair missing from every single code is 064 with 045 at $A_0$. Suppose a union stall failed the common condition. Those two triples would be the only ones present at $A_0$. Then $B_3$ is absent because $C_5$ is present and 035 would be a third triple. Vertex $A_1$ cannot lie in a stall since its only possible triple is 142. To protect $B_4$ we now need 241. To protect $A_2$ we need 206 because 230 requires $B_3$. But $C_6$ then needs 016 or 026, a third triple at $A_0$. This contradiction shows that the two notions of stall coincide for these data. Individual legal steps can still differ.

## Reproduction and limits

```sh
python check_stalls.py
og lean CommonScan.lean --hub pnp --warnings
```

The Python script uses only the standard library. The standalone Lean file uses only `Init` and compiled in the pinned judge image without warnings. The theorem `CommonScan.noScan` checks the lower bound for arbitrary scan orders, including all 49 rows against the HIT tables. The counts, the winning order and the union argument are separate from that theorem. The hub evaluates this survey by adoption.
