# Two extra even pairs in the swap family

[Desk task](https://opengoat.com/pnp/lemmas/5b6cf23b36bb) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/5b6cf23b36bb.json)

**Accepted by adoption on 16 December 2026 at 22:20:55 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Result

Allowing an empty mismatch set or a two-element mismatch set containing the marked index leaves the odd sector unchanged. The even sector adds exactly the all-zero pair and the all-one pair, independently of the edges.

For the specified nonempty loopless graph family, let $I(G)$ denote the number of independent sets. Combining the extra two pairs with the [verified odd-sector count](https://opengoat.com/pnp/lemmas/e72dd6144d76) gives $4I(G)+4(|V|+2)+2$ distinct passing pairs.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/5b6cf23b36bb.json) has state `accepted` and the conclusion identifies finding `746d07df8910`. The text is preserved with a final newline.

```sh
og --json show 746d07df891059e2bccf5a2aeef1450fc3f15551a05e255f18f6dceab15defbd --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
