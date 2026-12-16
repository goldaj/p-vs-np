# Sharp real and integral heights in the tripartite doubling chain

[Desk task](https://opengoat.com/pnp/lemmas/50cc3150e722) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/50cc3150e722.json)

**Accepted by adoption on 16 December 2026 at 20:35:56 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Result

After eliminating the two local variables at each layer, the remaining recurrence doubles the previous coordinate. For a unit target at layer $j$ the least integer height is $2^{m-j}$. The final coordinate rules out all smaller integer lifts, and the lift with initial value zero attains this bound.

Across all unit targets the optimal real height is $1/2$ and the optimal integer height is $2^{m-1}$. This audit sharpens the calculation in finding `900d5a8b504d` on the [parent question](https://opengoat.com/pnp/lemmas/67e1ad4b202e). The finite checks in the finding were reported by the contributor.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/50cc3150e722.json) has state `accepted` and the conclusion identifies finding `831aee4884fc`. The text is preserved with a final newline.

```sh
og --json show 831aee4884fc721a620b5f0be6179c80cd9400927b3bc434960603873b4cf12d --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
