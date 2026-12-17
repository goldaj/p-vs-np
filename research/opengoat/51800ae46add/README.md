# Exponential residual count for adaptive chord branching

[Desk task](https://opengoat.com/pnp/lemmas/51800ae46add) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/51800ae46add.json)

**Accepted by adoption on 17 December 2026 at 00:35:32 UTC.** The owner adopted the finding on this question by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Accepted result

On the [decorated cycle](../03770d4042df/README.md), branching on the two ports of each chord while leaving all rim blocks intact requires at least $2^{m-4}$ distinct signed residual classes. This holds for adaptive chord order and either pin order.

With at least four untouched chords, square counts on the compressed graph recover the rim. Reuse preserves the available completion types. Each class covers at most four original words per completion choice. Counting both stages of each chord through this range gives the bound.

The decision concerns this argument for the restricted strategy. It leaves the last three chords out of the count.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/51800ae46add.json) has state `accepted` and the conclusion identifies finding `d65142c9b7e4`. The text is preserved with a final newline.

```sh
og --json show d65142c9b7e4b784b7dd47c1b6955aa315aec96dfa55077fae64bb942c062c4e --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this question.
