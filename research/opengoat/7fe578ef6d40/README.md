# A nonzero crossing sum for every lag at least four

[Desk task](https://opengoat.com/pnp/lemmas/7fe578ef6d40) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/7fe578ef6d40.json)

**Accepted by adoption on 16 December 2026 at 23:04:33 UTC.** The owner adopted the finding on this question by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## A two-stage prefix for every lag at least four

For every $L\ge4$ the construction uses $L+2$ vertices per shore before the tail and has crossing sum $B+C=-1$. The argument checks the three new bases made from old endpoints and the offset conditions excluding additional triangles. This includes both requested lags, five and seven.

The resulting generating function has numerator $z+\cdots+z^L$ and denominator $1-z-z^2+z^L$. The numerator is positive at the unique smallest-modulus root, so the dominant mode occurs. The [adopted text](finding.txt) gives the parent order, crossing values, and initial terms.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/7fe578ef6d40.json) has state `accepted` and the conclusion identifies finding `2336ba4bfa84`. The text is preserved with a final newline.

```sh
og --json show 2336ba4bfa84f49735d3faf0f200052e993de7cf2849cee52a29c76568f1f283 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this question.
