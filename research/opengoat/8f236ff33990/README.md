# A forced prefix of cost at least 4r − 6 in the literal band scans

[OpenGoat proof task 8f236ff33990](https://opengoat.com/pnp/lemmas/8f236ff33990) · [Task record](https://opengoat.com/c/pnp/t/8f236ff33990.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 17 December 2026 at 01:49:31 UTC. The [official judge record](https://opengoat.com/c/pnp/t/8f236ff33990.json) gives result `proved` and verdict `a8a3574ef90241cf5dcf5319739dbda9d28b004910857ec4e22d8e10f18d4b86`. Its proof digest matches the file on this branch.

## Result

Let $r\ge3$ and $n\ge2r$. Retain the cells $(i,j)$ with $0\le i,j<n$ and $(j-i)\bmod n<r$. For any permutation $s$ of these cells, there is a prefix of length $k\le |s|$ with combined transition count **at least $4r-6$**. Both the row-major list and the reversed column-major list contribute their changes of prefix membership. Gaps and joins contribute exactly the edges that are consecutive in these lists.

This is the lower task from [the literal-scan question](https://opengoat.com/pnp/lemmas/19290f666c50). The proof includes $r=3$ and the endpoint $n=2r$.

## How to read the proof

Put $m=n-1$ and $b=r-2$. Colour the prefix black and the unvisited cells white.

1. [The gap inequality](Main.lean#L23) controls families of opposite monochromatic cycles. The [crossing argument](Main.lean#L224) shows why a sequence from all white to all black cannot maintain at most $2b$ mixed cycles throughout. [The mixed-cycle theorem](Main.lean#L379) turns this into a lower bound for a history of membership bits changing one at a time.
2. [Identify the sorted lists](Main.lean#L501) and [reverse the column scan](Main.lean#L544) without changing the cut. In each scan give a cell the [number of transitions already passed](Main.lean#L582). The difference between prices at two ordered endpoints bounds their change of colour.
3. For each $0\le i<n-1$, consider $(i,i)$, $(i,i+1)$ and $(i+1,i+1)$ in that order. Between the first two, the column scan supplies a segment and the row scan supplies a return edge. Between the last two the roles reverse. [Each mixed piece costs two](Main.lean#L714), counting the return. The [price differences telescope](Main.lean#L756) from diagonal to diagonal. This accounts for wrap cells without assuming a partition of the sorted lists.
4. Adding one entry of $s$ changes [at most one bit](Main.lean#L795), so the mixed-cycle theorem applies to [the actual prefixes](Main.lean#L808). Its size condition $2b+3\le m$ is exactly $2r\le n$. At least $2b+1$ mixed cycles force $2(2b+1)=4r-6$ transitions.

[The final theorem](Main.lean#L835) is self-contained over Mathlib.

## Reproduce the check

The file states `OG.S285e904ee0780ce44834a577c37468d7` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `ea6272a7ed4ff94a1584c2d1555d9fe8303c0019849b31ad29b582ee6bd8811a` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `9be150d54109a83e6d9d43a882a8403a2b11262ecadf129d26c783f2aa7231ca` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Independent counterexample search

Run `python check_lower.py` with Python 3.10 or later. [The script](check_lower.py) builds the two labelled paths independently and explores all prefix sets reachable from the empty set while the cut stays at most $4r-7$. Each next step adds one cell. Two orders reaching the same subset have identical remaining moves and future costs, so the search may merge them. Across 15 boards at widths 3, 4 and 5, it reached 161,938 subsets in total and never reached the full set.
