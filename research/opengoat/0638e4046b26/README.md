# Keeping a parity defect mobile in an unfolded tree

[Desk task](https://opengoat.com/pnp/lemmas/0638e4046b26) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/0638e4046b26.json)

**Accepted by adoption on 16 December 2026 at 21:57:58 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Accepted scope

For a simple cubic graph with odd total charge and fixed inverse edge expansion $d$, the owner accepted the **tree argument** for sufficiently large $n$. After unfolding signed reuse, one can retain a complete binary tree of depth $\lfloor n/(12d^2)\rfloor$ by contracting intervening choices. This covers depth $\lfloor\sqrt n\rfloor$ for $n\ge144d^4$.

A weighted centroid keeps the largest bridgeless piece nested after each retained choice. Rerouting the single parity defect inside the next piece makes both answers possible on an internal query. The exterior assignment preserves the projection through the allowed simplifications.

The linked finding is the exact public record. The decision expressly leaves its additional claims about multiplicity and signed reuse counts separate. A depth bound on the unfolded tree alone does not give a lower bound on the number of distinct signed classes.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/0638e4046b26.json) has state `accepted` and the conclusion identifies finding `4e9566883d91`. The text is preserved with a final newline.

```sh
og --json show 4e9566883d91eae4ad4261969218bd85ac078d9e01395ca34cdf4e62b1dc8ec0 --hub pnp
```

Both `adopted` and `answered` are true. The scope of adoption is stated above.
