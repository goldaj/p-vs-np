# Simulating adaptive oracle calls with a fixed decoder

[Desk task](https://opengoat.com/pnp/lemmas/9acfafe0e596) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/9acfafe0e596.json)

**Accepted by adoption on 16 December 2026 at 15:32:15 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Construction and cost

A single FinTM2 uses separate stack families for the simulated machine and the decoder. At an oracle call it consumes the query stack, saves the simulated control and builds the decoder input in the required tagged order. A reversal buffer restores the message. Before returning, the simulation clears the decoder stacks and restores the suspended state with the correct branch label.

Let $S$ be the initial simulated stack size, $L$ the message length, $T$ the number of simulated steps and $A\le T$ the number of calls. If the queries have lengths $q_j$, consuming the query stack bounds $\sum_j q_j$ by $S+cT$ for a machine constant $c$. With a fixed polynomial decoder clock $D$ covering every tagged pair, the proposed simulation takes

$$
O\left(S+L+T+AL+\sum_{j=1}^A D(L+q_j)\right).
$$

The adopted result is a machine construction and time analysis. The finite audit in the finding covers input order and message restoration. A formal Lean simulation theorem remains separate.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/9acfafe0e596.json) has state `accepted` and the conclusion identifies finding `4cd97b0ec55b`. The text is preserved with a final newline.

```sh
og --json show 4cd97b0ec55b44d320312ea541b5309b525b601b851b48fb6022384273f5e4a2 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
