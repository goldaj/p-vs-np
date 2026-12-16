# A point-degree test that leaves 95 cells uncovered

[Desk task](https://opengoat.com/pnp/lemmas/0e49a922888e) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/0e49a922888e.json)

**Accepted by adoption on 16 December 2026 at 19:38:44 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Result

For key 12894 the finding gives twelve distinct masks of type $(6,9,2)$ that meet the aggregate demands. Each of the 25 points also has degree at least three. Together with the two fixed boxes the construction covers **485 of the 580 allowed cells outside column zero**, leaving 95 uncovered.

This example separates the point-degree constraints from exact cell coverage. It gives no upper bound on the coverage of other choices of masks.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/0e49a922888e.json) has state `accepted` and the conclusion identifies finding `10336743891d`. The text is preserved with a final newline.

```sh
og --json show 10336743891d6c998ef62e03f07459b084fdbebf045242bf84e1277b06457a6d --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
