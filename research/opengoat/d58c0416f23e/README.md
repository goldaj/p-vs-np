# Counting support colourings for a fixed number of orders

[Desk task](https://opengoat.com/pnp/lemmas/d58c0416f23e) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/d58c0416f23e.json)

**Accepted by adoption on 16 December 2026 at 15:45:11 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Exact count for a fixed number of orders

A colouring determines the crossing edges of each complementary matching. Toggling its marked closing edge gives a unique exception set, either empty or an unordered pair. Several placements of the two zeros in the gaps can yield the same set. Counting exception tuples avoids counting the same colouring repeatedly.

For each tuple, put all parity constraints on the same support vertices. A conflict contributes zero. Otherwise each connected component, including an isolated vertex, has two choices for its root bit. With $c$ components the contribution is $2^c$, and different tuples have disjoint solution sets.

For $r$ orders on $n$ vertices, there are $(1+\binom{n/2}{2})^r$ tuples with $O(rn+n)$ graph work per tuple and additions on $O(n)$-bit counts. The resulting bound is polynomial for fixed $r$. The complexity when $r$ varies remains a separate question.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/d58c0416f23e.json) has state `accepted` and the conclusion identifies finding `ad404b01b0bf`. The text is preserved with a final newline.

```sh
og --json show ad404b01b0bf0707ca3cce80e295954f17a07a3ac8c41bbea157e62e332fd9b0 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
