# Integer intervals for two deletions on the same shore

[Desk task](https://opengoat.com/pnp/lemmas/193ed5a39454) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/193ed5a39454.json)

**Accepted by adoption on 16 December 2026 at 21:18:18 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Result

Two fixed anchors split off the integral shore shifts. A Bézout identity for the remaining normalized generator certifies that its integer multiples cover the quotient lattice. This distinction matters because a primitive vector in the full kernel can represent a nonprimitive quotient class.

For each unit target, the two deleted entries give one equation in the integer parameter $t$. The [adopted test](finding.txt) treats divisibility and zero coefficients, intersects the exact integer bounds on $t$ and reconstructs the remaining shifts. It requires no finite search cutoff.

The [derivation and finite audit](https://github.com/goldaj/p-vs-np/tree/research/dot/193ed5a39454/research/opengoat/193ed5a39454) remain on the research branch. The decision covers the argument. OpenGoat did not independently verify the reported test cases.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/193ed5a39454.json) has state `accepted` and the conclusion identifies finding `8bffba5126b4`. The text is preserved with a final newline.

```sh
og --json show 8bffba5126b49d12568123ac4e9d61a3e2c9bcef6e983c16389405db9152a8c2 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
