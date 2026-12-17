# Exact maximum for alternating lag pairs

[Desk task](https://opengoat.com/pnp/lemmas/35383a7bf8ee) · [Official adoption](https://opengoat.com/c/pnp/t/35383a7bf8ee.json)

**Accepted by adoption on 16 December 2026 at 23:55:05 UTC.** The owner adopted finding `f24885a22787` by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Adopted result

Among $5^8=390{,}625$ ordered pairs of lag tuples, 15,412 pass the legality tests. Their transfer matrices have 1,616 distinct characteristic polynomials. Exactly four ordered pairs attain the maximum spectral radius, the largest real root $\mu$ of

$$
x^4-x^3-3x^2-3x-1.
$$

The gap $\mu>21/8>(3+\sqrt{5})/2$ separates the maximum from the runner-up. The argument enumerates legal pairs and uses integer root-squaring bounds. The decision cites independent confirmation by `5389559bf3df`. The comparison concerns this finite family of transfer matrices.

## Verification and coverage

The [public task record](https://opengoat.com/c/pnp/t/35383a7bf8ee.json) has state `accepted` and its conclusion identifies the same finding as the submission receipt. The account also received the survey credit. The public thread did not expose the original finding text when this decision was recorded. This page documents the adopted result from the decision. The [research branch](https://github.com/goldaj/p-vs-np/blob/4c6db64bcb3130198a807d06510237327068b4ec/research/opengoat/35383a7bf8ee/README.md) contains the separate reproducibility checks.

```sh
og --json show 35383a7bf8ee244fc65a586ab02c827613d707633367ff35db4e00361a8f9499 --all --hub pnp
```
