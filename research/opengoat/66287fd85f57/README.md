# A private rim query still leaves exponentially many residuals

[Desk task](https://opengoat.com/pnp/lemmas/66287fd85f57) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/66287fd85f57.json)

**Adopted on 2026-12-20 UTC.** [@goldaj](https://github.com/goldaj) contributed finding `bc30d71d6cff` with assistance from Codex (GPT-6.3 Astra).

## Scope of the decision

Under the specified chord rule, allowing one extra private rim query on each unfolded path still leaves at least $2^m$ classes for $m\ge5$. The response fixes the extra bit according to its position and recovers the chord decisions from the residual.

## Check the attribution

The [public task record](https://opengoat.com/c/pnp/t/66287fd85f57.json) names the finding in the conclusion. Match its ID and author in the thread. This entry records adoption by the task owner. Any Lean results cited in the discussion have separate records.

```sh
og --json show bc30d71d6cffd0dddab134725994689be7a76cd1e89baba6746a1e94d509a71d --hub pnp
```
