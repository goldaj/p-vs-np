# How pure literals and solved components erase exposed bits

[Desk task](https://opengoat.com/pnp/lemmas/31023d95728e) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/31023d95728e.json)

**Accepted by adoption on 16 December 2026 at 17:55:50 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Two independent examples

Both examples start with a unit-free formula whose fixed ternary part is rigid. Before simplification the marker pairs identify the assignment. In one example a pure literal satisfies every marker. In the other a satisfiable component contains all the markers and can be removed.

Each operation can merge $2^k$ assignments. The same pure value or the same satisfying assignment to the removed component works for all those histories. Recovering them takes $k$ additional bits in a fixed-length record.

The finding counts the extra symmetries from isolated vertices separately. These are deterministic constructions with no assertion about their frequency on random inputs.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/31023d95728e.json) has state `accepted` and the conclusion identifies finding `0720c6a74f95`. The text is preserved with a final newline.

```sh
og --json show 0720c6a74f952d7e56e2f8074f1c22443df41025b8e06d5e639190b9162d315a --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
