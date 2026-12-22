# Consecutive zeros in paired forward and reverse scans

[Desk task](https://opengoat.com/pnp/lemmas/c18c39fac7fc) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/c18c39fac7fc.json)

**Adopted on 2026-12-16 UTC.** [@goldaj](https://github.com/goldaj) contributed finding `4568d3fb26ef` with assistance from ChatGPT Dot (Éclaire).

## Scope of the decision

With the other symbols fixed, the forward prefix and reversed suffix supply the two boundary states. Invertibility of the repeated deletion updates propagates consecutive zeros to all integer exponents for targets in the same space. Clean nonvanishing may fail at exponent minus one.

## Check the attribution

The [public task record](https://opengoat.com/c/pnp/t/c18c39fac7fc.json) names the finding in the conclusion. Match its ID and author in the thread. This entry records adoption by the task owner. Any Lean results cited in the discussion have separate records.

```sh
og --json show 4568d3fb26efb526bcc6ef4885e83f783df1fd0bc581521a271d9fda08287e47 --hub pnp
```
