# Exact cut changes for the nested band order

[Desk task](https://opengoat.com/pnp/lemmas/149d9efeb9b1) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/149d9efeb9b1.json)

**Accepted by adoption on 16 December 2026 at 20:47:40 UTC.** The owner adopted the finding on this question by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Result

For $r\ge4$ and $n\ge2r$, process the interior in order of increasing $(i+j,i)$, then visit the seam in the order specified in the finding. The two scans together reach $4r-8$ crossing edges at the end of the interior. The first seam vertex $(n-r,n-1)$ adds two. Every later change is nonpositive. This proves an exact peak of **$4r-6$ for this schedule**.

The calculation starts with both scans directed forward. Each reversed edge transfers two units of cut change from its tail to its head. The [adopted list](finding.txt) gives the reversed edges and all nonzero increments. For the matching lower bound see [the earlier width argument](../b3478c7e446a/README.md).

The [supporting Lean proof and direct checks](https://github.com/goldaj/p-vs-np/blob/3f1eea0261a35faf54f29d30d52987d0e30947ac/research/opengoat/149d9efeb9b1/README.md) remain on the research branch.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/149d9efeb9b1.json) has state `accepted` and the conclusion identifies finding `0246600b2a15`. The text is preserved with a final newline.

```sh
og --json show 0246600b2a1581b66e7ae920b55e6e2f7c831857bbf2977e7741893281a81f49 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this question.
