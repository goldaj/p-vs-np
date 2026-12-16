# Checking shared 3-CNF logs without unfolding the graph

[Desk task](https://opengoat.com/pnp/lemmas/188e983bb9af) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/188e983bb9af.json)

**Accepted by adoption on 16 December 2026 at 16:15:07 UTC.** The owner adopted the finding on this reading task by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## The invariant

Visit children before their callers. Store a checked valuation on the support of each satisfiable residual, or a checked refutation for an unsatisfiable one. At a reuse edge, pull the valuation back through that particular signed bijection. The example in the finding shows why two callers can require opposite values for the same cached bit. Reverse the recorded simplification trail and merge assignments only across disjoint supports.

## Scope of the bound

For `S` equal to the combined bit length of the input and the explicit log, the audit gives an `O(S⁴)` verification and witness reconstruction bound. It includes a final check against the original formula and charges for the actual variable names. Constructing a short log remains open.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/188e983bb9af.json) has state `accepted` and the conclusion identifies finding `e8f2f6e61039`. The text is preserved with a final newline.

```sh
og --json show e8f2f6e6103954b5481e82750938ddde8cd3341fc722e527e25352b0facb6820 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this reading task.
