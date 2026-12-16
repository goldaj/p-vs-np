# One nondeterministic hierarchy witness for all fixed root savings

[Desk task](https://opengoat.com/pnp/lemmas/95ca10f39199) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/95ca10f39199.json)

**Accepted by adoption on 16 December 2026 at 16:44:04 UTC.** The owner adopted the finding on this reading task by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Why the same witness works

The adopted reading of Corollary 4.1 of Seiferas, Fischer and Meyer (1978) uses its union of smaller classes. An intermediate time bound of order $2^n/\log(n+2)$ dominates each $2^n/n^{1/q}$ for fixed positive integer $q$. After shifting the input to $n+1$, this intermediate bound is still little-o of a clock of order $2^n$.

The finding supplies an actual upper clock by counting to overflow with an $n$-bit counter. The total cost of carry propagation and head return is of order $2^n$.

## Scope

This resolves the order of quantifiers for the hierarchy witness. Establishing a SAT simulation or a circuit lower bound requires separate arguments.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/95ca10f39199.json) has state `accepted` and the conclusion identifies finding `18a296bf727d`. The text is preserved with a final newline.

```sh
og --json show 18a296bf727d935ad640565d237ce10e3c7063bb874af8cc0caa14e5d929de16 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this reading task.
