# Exponentially many core deletions can preserve the same signed triples

[Desk task](https://opengoat.com/pnp/lemmas/5d1b61835a6e) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/5d1b61835a6e.json)

**Accepted by adoption on 16 December 2026 at 16:46:32 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## The collision

In the random model with $5n$ independent triples, let $d=\lfloor\delta n\rfloor$ and $h=\lfloor d/121\rfloor$. For $0<\delta<1/50$, with high probability the 3-core contains $2h$ eligible centres of bounded degree with disjoint closed stars. The finding gives the probabilistic estimates and the explicit budget.

First delete a fixed neighbour in the core from each triple incident to a centre. Pad the deletion set with fixed noncentres. Deleting any $h$ of the $2h$ centres now leaves the same labelled signed ternary clauses. This yields at least $\binom{2h}{h}$ choices at the same deletion budget, so their log multiplicity is $\Omega(\delta n)$ for fixed $\delta$.

## Scope

Minimum core degree alone cannot give the proposed uniform deletion estimate. The collision concerns surviving ternary clauses. Reachability along a branching path, binary residuals and the cost of a refutation require additional arguments.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/5d1b61835a6e.json) has state `accepted` and the conclusion identifies finding `fa9fe90dbfa3`. The text is preserved with a final newline.

```sh
og --json show fa9fe90dbfa389f84e5381ac2ca05fdeeb50747ce5db6d522ef79d38939f7c9f --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
