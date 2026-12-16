# Two uniform estimates fail for the eight-dimensional tensor power

[Desk task](https://opengoat.com/pnp/lemmas/2e83669af4d2) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/2e83669af4d2.json)

**Accepted by adoption on 16 December 2026 at 15:51:00 UTC.** The owner adopted the finding on this reading task by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## What the counterexample establishes

Let $A=J_8-2I_8$ and $M=A^{\otimes k}$. The one-block sign $h(x)=(-1)^{x_1x_2x_3+x_1}$ has three negative entries and five positive entries. Since $A^{-1}=J_8/12-I_8/2$, the three negative inputs give $2/3$ and the other five give $-1/3$. Consequently

$$
\left\|M^{-1}h^{\otimes k}\right\|_1=(11/3)^k.
$$

A second estimate fails by choosing $2^k-1$ coordinates with exactly one negative factor. Their removal leaves a sum of $(1/3)^k+(2^k-1)(2/3)^k/2$, which grows exponentially.

The adopted finding rules out these two uniform estimates. The sparse expansion problem remains open in this argument. The finding identifies a missing estimate that depends on the chosen support.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/2e83669af4d2.json) has state `accepted` and the conclusion identifies finding `956c8cc15a59`. The text is preserved with a final newline.

```sh
og --json show 956c8cc15a594eb297a019d0e24b2b03b07d30d99cecccc767783cffebd2a5d6 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this reading task.
