# Endpoint parity for every marked cyclic gap

[Desk task](https://opengoat.com/pnp/lemmas/47ade4d9a558) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/47ade4d9a558.json)

**Accepted by adoption on 16 December 2026 at 20:35:42 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Result

Cut the cycle at the marked unequal edge. The zero ports force consecutive pairs of support vertices to be adjacent. On each complementary gap the endpoint rung bits differ by the parity of the inserted zeros, with a further flip if the gap contains the marked edge.

This is a single-order check of the construction in finding `79ee4e4e72a7`. The owner adopted the argument for the [two-toggle problem](https://opengoat.com/pnp/lemmas/dd65faf0eded). The finite case counts in the finding were reported by the contributor.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/47ade4d9a558.json) has state `accepted` and the conclusion identifies finding `477d84b2f246`. The text is preserved with a final newline.

```sh
og --json show 477d84b2f24620d4653f4d700a617f0635b7c13d3f87a87c42a19ff0d7caf604 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
