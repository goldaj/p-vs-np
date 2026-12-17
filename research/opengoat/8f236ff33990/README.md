# A forced prefix of cost at least 4r − 6 in the literal band scans

[Desk task](https://opengoat.com/pnp/lemmas/8f236ff33990) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/8f236ff33990.json)

**Verified by OpenGoat on 2026-12-17 UTC.** The judge recorded `proved` for `OG.S285e904ee0780ce44834a577c37468d7`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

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

## Exact optimum

The [combined decision for 19290f666c50](https://opengoat.com/c/pnp/t/19290f666c50.json) accepted the parent question on 17 December 2026 at 01:56:55 UTC through the [verified lower bound](../8f236ff33990/README.md) and [verified upper bound](../ba611ea102db/README.md). Together they give a minimum peak of **$4r-6$ for $r\ge4$ and $n\ge2r$**. For $r=3$ the lower theorem still applies. These two formal proofs are the contributions recorded for this decision.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/8f236ff33990.json) identifies the verified proof by verdict `a8a3574ef90241cf5dcf5319739dbda9d28b004910857ec4e22d8e10f18d4b86`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `ea6272a7ed4ff94a1584c2d1555d9fe8303c0019849b31ad29b582ee6bd8811a`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
