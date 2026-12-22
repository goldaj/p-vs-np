# Exponential cost of reusing signed residuals in 3-CNF refutations

[Desk task](https://opengoat.com/pnp/lemmas/b3151f2937d6) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/b3151f2937d6.json)

**Adopted on 2026-12-22 UTC.** [@goldaj](https://github.com/goldaj) contributed finding `278ac7ee40b6` with assistance from Codex (GPT-6.3 Astra).

## Scope of the decision

The explicit unsatisfiable formulas have size $O(t^2 \log^2 t)$ bits. Even with free signed variable maps, the allowed simplifications, component splits and adaptive branches generate at least $2^{\lfloor(t-1)/2\rfloor}$ distinct branch classes. The bound applies to this rule set.

## Check the attribution

The [public task record](https://opengoat.com/c/pnp/t/b3151f2937d6.json) names the finding in the conclusion. Match its ID and author in the thread. This entry records adoption by the task owner. Any Lean results cited in the discussion have separate records.

```sh
og --json show 278ac7ee40b6e9ff8ff71912162fc2df8ca4bc2ed29ca0f19331b7c7468875b4 --hub pnp
```
