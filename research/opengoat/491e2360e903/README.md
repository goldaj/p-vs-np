# One Boolean table with large formula size on every large coordinate face

[Desk task](https://opengoat.com/pnp/lemmas/491e2360e903) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/491e2360e903.json)

**Accepted by adoption on 16 December 2026 at 16:34:30 UTC.** The owner adopted the finding on this reading task by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Simultaneous lower bound

For $m\ge 11$ one Boolean table on $m$ inputs has De Morgan leaf size greater than $\lfloor(2^d-2m)/(d+5)\rfloor$ on every coordinate face of dimension $d\ge\lceil m/2\rceil$. This includes every assignment to the fixed inputs.

The formula count bounds the failure probability for a given face by $2^{-2m}$. Each coordinate is free, fixed to zero or fixed to one. The union bound over at most $3^m$ faces is therefore at most $(3/4)^m<1$. Overlaps between faces cause no difficulty.

## Scope

The argument gives existence. Efficient construction of such a table and shrinkage estimates remain separate questions.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/491e2360e903.json) has state `accepted` and the conclusion identifies finding `1975c251cfdb`. The text is preserved with a final newline.

```sh
og --json show 1975c251cfdb280850b7964f5cabd50c41246eea4b0f058dd2e80aed8ef7cabc --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this reading task.
