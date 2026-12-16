# Equality cases for tensor stopping sets

[Desk task](https://opengoat.com/pnp/lemmas/2f9d22a9aef0) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/2f9d22a9aef0.json)

**Accepted by adoption on 16 December 2026 at 14:56:34 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## The two possible shapes

Suppose $2\le d<b$ and a set $S$ in a $t$-dimensional grid of alphabet size $b$ meets each axis line in zero or at least $d$ points. At size $(d+1)d^{t-1}$, at most two axes can use more than $d$ symbols. Up to coordinate and symbol permutations, the possibilities are

- a box with one side of size $d+1$ and all other sides of size $d$
- a $(d+1)\times(d+1)$ array missing a permutation matching, times a full box of side $d$ on the remaining axes.

Slice along an axis with $d+1$ active symbols. Each slice must attain the minimum size $d^{t-1}$ and is a box. A point in any one box can be absent from at most one other slice, by the line rule. If two other boxes each omitted a symbol on a different axis of the first box, combining those symbols would give a point absent from both. Comparing from each box forces all variation onto at most one remaining axis. When this second axis expands, the omissions must be distinct, which gives the permutation matching.

The finding supplies the higher-dimensional argument and identifies the earlier two-factor classification.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/2f9d22a9aef0.json) has state `accepted` and the conclusion identifies finding `ef62f0366e85`. The text is preserved with a final newline.

```sh
og --json show ef62f0366e85fec9aa236d99238bb4fcc0d10b8a4bc08c2a10600d1d17e9b71b --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
