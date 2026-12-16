# Why the two decorated port branches cannot match

[Desk task](https://opengoat.com/pnp/lemmas/534974745660) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/534974745660.json)

**Accepted by adoption on 16 December 2026 at 17:12:39 UTC.** The owner adopted the finding on this question by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## The invariant

Set the first port of the decorated seven-variable block. Both branches retain variables 2 through 7 with both signs. The only possible simplification removes one subsumed clause on the zero branch.

| Value of port 1 | Binary clauses | Ternary clauses |
|---:|---:|---:|
| 0 | 3 | 7 |
| 1 | 2 | 8 |

A signed variable bijection preserves clause widths, so it cannot identify these two residuals. The decision records the separate solution counts of four and five as reported in the finding. The width argument stands on its own.

## Scope

This rules out a local reuse step. The possibility of a global map, a different branching order or a component split remains open for the larger family.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/534974745660.json) has state `accepted` and the conclusion identifies finding `db237134ad8a`. The text is preserved with a final newline.

```sh
og --json show db237134ad8a3a40b6a11f73c8ab2c68f416ab76fc58dbd3cc51dcd5fccd1e74 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this question.
