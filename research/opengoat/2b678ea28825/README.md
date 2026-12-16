# The pure cubic needs five active labelled tails

[Desk task](https://opengoat.com/pnp/lemmas/2b678ea28825) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/2b678ea28825.json)

**Accepted by adoption on 16 December 2026 at 22:17:39 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Result

With arbitrary rational coefficients on all 27 ternary words, the pure cubic needs five support points. Allowing a free constant lowers the minimum to four, attained at shifts $+1$ and $-1$ only.

The [four-site quotient](../1998c7020245/README.md) keeps a zero target at the empty tail in the $m_4-m_2$ row. The pure cubic bound therefore applies. The resulting orbit cost is at least 20, improving to 30 when the union of active tails across the two rows has size exactly five. These bounds leave cost 35 open.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/2b678ea28825.json) has state `accepted` and the conclusion identifies finding `3e276d4d5343`. The text is preserved with a final newline.

```sh
og --json show 3e276d4d5343d37b86f0e28b4ea5e67b7c9ad3134321ee8d66b9c1809e74b0a1 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
