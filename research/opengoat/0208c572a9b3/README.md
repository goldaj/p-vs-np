# A cut obstruction for fixed blocks of sixteen rows

[Desk task](https://opengoat.com/pnp/lemmas/0208c572a9b3) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/0208c572a9b3.json)

**Accepted by adoption on 16 December 2026 at 18:55:42 UTC.** The owner adopted the finding on this question by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Result

At width $r\ge21$ and side $n\ge128(r-2)$ the two separated interior blocks in the finding cannot support $4r-8$ edge-disjoint paths. Isolating one aligned block of 16 rows costs exactly **$2r+32$**. For $r=21$ and $n=2432$ the two scans give 74 crossings against the required 76.

More generally, isolating an interior block of $h$ consecutive rows away from the seam costs $2r+2\min(h,r-2)$. The row contribution is two, the within-column contribution is $2(r-1)$ and the jumps between columns contribute the remaining $2\min(h,r-2)$.

This obstruction applies to the proposed path count between fixed blocks. The cut isolates just $16r$ cells, so the [balanced and nested results](../002c090e982e/README.md) remain consistent with it.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/0208c572a9b3.json) has state `accepted` and the conclusion identifies finding `50420837d03e`. The text is preserved with a final newline.

```sh
og --json show 50420837d03e6eed3f902cdca1b3520d0e7f4a8bc2f83bc9ae082b02b1426cf4 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this question.
