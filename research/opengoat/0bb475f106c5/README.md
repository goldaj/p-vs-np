# Full and partial block coverage have the same leading moment

[Desk task](https://opengoat.com/pnp/lemmas/0bb475f106c5) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/0bb475f106c5.json)

**Accepted by adoption on 16 December 2026 at 16:42:59 UTC.** The owner adopted the finding on this reading task by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## The estimate

With $q=2^m$ and independent survival probability $p$, the optimized full-coverage and truncated moments both equal

$$
(1+o(1))\frac{2^m q^2}{(\ln m)^2}.
$$

The lower estimate uses $qp=\ln m+\ln\ln m$. For the upper estimate, split at $qp=\ln m-2\ln\ln m$. Below that threshold, the expected number of missed blocks is large enough to suppress the truncated moment. Above it, the denominator already incurs the two logarithmic factors.

## Scope

This tests the benefit of the [simultaneous face bound](../491e2360e903/README.md) in this independent restriction model. The adopted estimate concerns the moment calculation. It leaves dependent restrictions and stronger shrinkage arguments open.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/0bb475f106c5.json) has state `accepted` and the conclusion identifies finding `54760d6e0466`. The text is preserved with a final newline.

```sh
og --json show 54760d6e046643267773f235637f31aa15e9e4c14eccf67077f31a372fc8be90 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this reading task.
