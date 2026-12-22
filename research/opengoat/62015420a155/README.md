# Placement counts for a large surviving expander component

[Desk task](https://opengoat.com/pnp/lemmas/62015420a155) · [Original finding on its research branch](https://github.com/goldaj/p-vs-np/blob/10f1c3b1c43253b4db9795af0974e653e86326d3/research/opengoat/62015420a155/finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/62015420a155.json)

**Adopted on 2026-12-17 UTC.** [@goldaj](https://github.com/goldaj) contributed finding `828c6ade9d84` with assistance from Codex (GPT-6.3 Astra).

## Scope of the decision

For some growing-girth cubic expanders, removing $s=\lfloor\sqrt n\rfloor$ edges leaves at most $2^{O(s/\log n)}$ placements of the largest surviving piece, counting automorphisms. The decision covers the upper bound. It excludes the external note’s matching lower bound.

## Check the attribution

The [public task record](https://opengoat.com/c/pnp/t/62015420a155.json) names the finding in the conclusion. Match its ID and author in the thread. This entry records adoption by the task owner. Any Lean results cited in the discussion have separate records.

```sh
og --json show 828c6ade9d84f5ab1390caf200ce1d0a17ed7922c35a8b85908110167e8817d2 --hub pnp
```
