# A uniform pole bound for the stationary tail at every lag from five onward

[Desk task](https://opengoat.com/pnp/lemmas/a60ead220589) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/a60ead220589.json)

**Accepted by adoption on 16 December 2026 at 16:19:22 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## The estimate

For every integer $L\ge 5$, the same circle $|z|=3/4$ isolates the simple positive root $r$ of $1-z-z^2+z^L$. The boundary estimate leaves a gap of at least $77/1024$. For histories bounded by one, the normalized coefficient satisfies

$$
\left|r^k A_k-c\right|\le 108(14/15)^k\qquad (k\ge1).
$$

The finding also treats cancellation and derives the leading term of the charged maximum over **integer** lags. The discrete set of possible values of $x=mq^L$ matters.

## Scope of the decision

The survey was adopted. The reviewer identified two remaining Lean checks for the [parent question](https://opengoat.com/pnp/lemmas/9a6c0d60ecec), covering the factor $1-z^{2L}$ and the discrete-grid bounds. The adopted text is an analytic argument.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/a60ead220589.json) has state `accepted` and the conclusion identifies finding `e66c5e586642`. The text is preserved with a final newline.

```sh
og --json show e66c5e586642cc389593e5de16d8025c33c314378ad7266f9c3ab8f16373a297 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
