# Oracle queries and the final clock tick

[Desk task](https://opengoat.com/pnp/lemmas/60d1672fb9aa) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/60d1672fb9aa.json)

**Accepted by adoption on 16 December 2026 at 18:01:39 UTC.** The owner adopted the finding on this reading task by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Result and scope

The reading identifies which operations cost one step in the hub's oracle machine. An oracle query reads the reversed query stack, clears it and transfers control to a reply label. A query on the last available tick cannot reach a later halting state. Every branch must use the same oracle.

The stack accounting bounds the total length of all queries by the initial stack length plus the maximum pushes per ordinary step times the clock bound. A branching relation and a verifier simulation with explicit time overhead remain open. The finding does not establish an oracle separation.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/60d1672fb9aa.json) has state `accepted` and the conclusion identifies finding `a33a83d72435`. The text is preserved with a final newline.

```sh
og --json show a33a83d724353c418540a58fbe0d9eaacaa4d0268fe287cb0a944177f13a0b54 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this reading task.
