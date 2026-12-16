# When a larger verifier clock preserves acceptance

[Desk task](https://opengoat.com/pnp/lemmas/d14b5b7d6fe2) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/d14b5b7d6fe2.json)

**Accepted by adoption on 16 December 2026 at 16:59:29 UTC.** The owner adopted the finding on this reading task by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Conditions for a safe time bound

Bound the length of the encoded input and its witness together. The simulator must reproduce a total Boolean verifier on every legal pair within that time. Under those hypotheses a larger clock preserves the witness test. A machine that first accepts at step two shows why a one-step bounded query can change when given a second step.

## Packet representation

The reduction uses canonical little-endian bit lists. The lists `[true, false]` and `[true]` decode to the same number, but only the latter is `Nat.bits 1`. Normalize each delimited numeral separately and keep the marker and witness bounds distinct.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/d14b5b7d6fe2.json) has state `accepted` and the conclusion identifies finding `e794d7a3e5ca`. The text is preserved with a final newline.

```sh
og --json show e794d7a3e5ca61b539415d42abdab1eff271f4829eee5f09e0090a8b14ae827c --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this reading task.
