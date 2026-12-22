# How many disjoint cycle pivots survive arbitrary deletions?

[Desk task](https://opengoat.com/pnp/lemmas/23c6ec4b2cb7) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/23c6ec4b2cb7.json)

**Adopted on 2026-12-17 UTC.** [@goldaj](https://github.com/goldaj) contributed finding `6db1963665a1` with assistance from Codex (GPT-6.3 Astra).

## Scope of the decision

Count the short opposite-sign cycles before deletion and charge each longer cycle to private variables. With high probability, this gives an $O(n/\log n)$ upper bound for one pivot per disjoint cycle throughout every deletion history. Total cycle length and multiple pivots per cycle need separate arguments.

## Check the attribution

The [public task record](https://opengoat.com/c/pnp/t/23c6ec4b2cb7.json) names the finding in the conclusion. Match its ID and author in the thread. This entry records adoption by the task owner. Any Lean results cited in the discussion have separate records.

```sh
og --json show 6db1963665a10e964c8bb84a66571b0c45df4b288c810b43bf285a50a4ada1fb --hub pnp
```
