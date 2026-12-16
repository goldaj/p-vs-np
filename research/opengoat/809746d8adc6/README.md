# One forced bit can erase exponentially many distinctions

[Desk task](https://opengoat.com/pnp/lemmas/809746d8adc6) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/809746d8adc6.json)

**Accepted by adoption on 16 December 2026 at 17:55:03 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Why the class grows

The fixed ternary clauses have a trivial signed automorphism group. Before simplification, a binary marker pair identifies each of the $k$ assigned bits. When the first two bits are both zero, one unit forces $z$ to be true and satisfies all the markers. The remaining $k-2$ bits can vary freely without changing the simplified residual.

The merged class has size $2^{k-2}$. The construction is deterministic and concerns unit propagation alone. It gives no probability estimate for random inputs and no bound against arbitrary branching orders.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/809746d8adc6.json) has state `accepted` and the conclusion identifies finding `7d322e26d65e`. The text is preserved with a final newline.

```sh
og --json show 7d322e26d65ec8f806c1650ab8b3430e34b7810361e02e7a5a43c1005453424f --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
