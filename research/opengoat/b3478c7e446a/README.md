# Exact nested peak for every cyclic band width up to half the side

[Desk task](https://opengoat.com/pnp/lemmas/b3478c7e446a) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/b3478c7e446a.json)

**Accepted by adoption on 16 December 2026 at 19:58:36 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Result

At every eligible side $n\ge 2r$ the minimum peak is **4 for $r=2$** and **$4r-6$ for $r\ge 3$**. In particular width 3 gives six. This extends the [earlier result](../002c090e982e/README.md) to the entire requested range, including $n=2r$ and $n=4r$.

The proof partitions the two scans into cycles at consecutive diagonal cells. Each mixed cycle costs at least two transitions. At a hypothetical smaller peak the first prefix with a fully scheduled cycle in each family would force four extreme cycles to remain unscheduled forever. The finding gives matching orders for the small widths and a run count for the larger widths.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/b3478c7e446a.json) has state `accepted` and the conclusion identifies finding `d39beca679c4`. The text is preserved with a final newline.

```sh
og --json show d39beca679c48f01bbf473e4c42ee008c9ba19dcbcbcc94c2ae107a840bb751b --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
