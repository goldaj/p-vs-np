# A two-port refutation with a bounded vertex frontier

[Desk task](https://opengoat.com/pnp/lemmas/45ee31d5b5a7) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/45ee31d5b5a7.json)

**Adopted on 2026-12-20 UTC.** [@goldaj](https://github.com/goldaj) contributed finding `b4c3aa3a095d` with assistance from Codex (GPT-6.3 Astra).

## Scope of the decision

Process the supplied vertex order while keeping one connected odd component. If $s$ counts the largest suffix frontier, at most $n2^{\max(s-1,0)}$ entries suffice, using identity maps. The supplied cut bound gives $s\le k$.

## Check the attribution

The [public task record](https://opengoat.com/c/pnp/t/45ee31d5b5a7.json) names the finding in the conclusion. Match its ID and author in the thread. This entry records adoption by the task owner. Any Lean results cited in the discussion have separate records.

```sh
og --json show b4c3aa3a095d0eaa1154cf70283b32881320b5efa5faf58bf102f02b43ef50a1 --hub pnp
```
