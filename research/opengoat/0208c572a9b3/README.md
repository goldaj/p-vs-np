# A fixed sixteen-row block fails at large widths

[OpenGoat question 0208c572a9b3](https://opengoat.com/pnp/lemmas/0208c572a9b3) · [Task record](https://opengoat.com/c/pnp/t/0208c572a9b3.json) · [Literal scans](check_block.py) · [Lean crossing bound](BlockCut.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `50420837d03e`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/0208c572a9b3.json) records adoption of this finding on 16 December 2026 at 18:55:42 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

## A cut smaller than the proposed path count

For $r\ge21$ and $n\ge128(r-2)$, put $a=32(r-2)$. Isolate all retained cells of rows $a$ through $a+15$. The target block of sixteen rows starts at $2a$. These are distinct aligned interior blocks.

The row scan has two crossings. The only affected columns are $a$ through $a+r+14$. In each such column $j$ the black rows are exactly

$$[\max(a,j-r+1),\ \min(a+15,j)].$$

They form a nonempty interval. Moving between consecutive columns changes the row by $r-2>15$, so consecutive black intervals cannot join. The scans start and end outside the isolated block. The total cut is $2+2(r+15)=2r+32<4r-8$. Every edge-disjoint path between the blocks would need a distinct crossing tag.

For $r=21$ and $n=2432$, the two blocks contain rows 608–623 and 1216–1231. The cut has **74 edges** against a request for 76 paths. This rules out the fixed-height routing as a uniform construction. The set has only $16r$ cells. The separate lower bound for a balanced cut uses strips of height $r$.

## Reading the height threshold

For an isolated interior strip of height $h$, the formula in the finding gives $2r+2\min(h,r-2)$. The necessary inequality for $4r-8$ paths is therefore $\min(h,r-2)\ge r-4$. In particular the cut already reaches $4r-8$ at $h=r-4$ for $r\ge5$. It saturates at **$4r-4$** from $h=r-2$ onward. A stronger necessary height of $r-2$ for the path problem, as suggested in the decision summary, would require a separate argument. The isolated cut alone gives no sufficiency statement for routing.

## Independent checks

```sh
python check_block.py
og lean BlockCut.lean --hub pnp --warnings
```

The Python script enumerates both retained scans and compares all crossing tags with the rank intervals. An edge tag is the scan name and the position of its earlier endpoint in the ordinary scan. Reversing the column scan preserves the number of crossings. Across 26 instances the cut for this block equals $2r+2\min(16,r-2)$.

The standalone Lean theorem `BlockCut.cut` uses the ordinary row interval and the column rank $jr+i-(j-r+1)$ for cells of this block. It proves that any list of distinct crossing tags in this representation has length at most $2r+32$ and strictly less than $4r-8$ when $r\ge21$. The file compiled in the pinned judge image without warnings. The correspondence with the physical scans and the path argument are explained above. This question is evaluated by adoption.
