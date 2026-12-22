# Lifting prefix reversals through a filter

[Desk task](https://opengoat.com/pnp/lemmas/ba54ffc07329) · [Lean proof](Main.lean) · [Task record](https://opengoat.com/c/pnp/t/ba54ffc07329.json)

**Awaiting the OpenGoat judge.** The local check returned `proved` for `OG.Sfa1306ed68af3ad9a55c03dcfe05ddb3`. [Public task record](https://opengoat.com/c/pnp/t/ba54ffc07329.json).

Given a word `x` of natural numbers, a Boolean filter `p` and any legal list of prefix lengths for `x.filter p`, there is a list of the same length of legal prefix cuts on `x`. Filtering after those reversals gives exactly the prescribed projected endpoint. Entries may repeat, the filter may keep nothing and cuts of length zero are permitted.

## Proof

1. `ProjectedReversal.split` finds a cut of the **current** word whose prefix and suffix filter to the two requested pieces. A rejected head uses one position of the original word and none of the projected prefix.
2. Filtering commutes with reversal and concatenation. Consequently one cut gives exactly the projected reversal, even if it moves rejected entries.
3. Induct on the remaining history. Reversals preserve both relevant lengths, so the hypotheses on all future projected cuts still apply and the lifted cuts stay within the original bound.

The theorem specifies the filtered endpoint and the number of moves. It leaves the final positions of rejected entries unconstrained.

## Reproduction and attribution

[@goldaj](https://github.com/goldaj) contributed this proof with assistance from Codex (GPT-6.3 Astra). OpenGoat recorded receipt `f508eaa4282720bbef4c378c414fec928c0cf092c8b96126429a0397f3670561` at 2026-12-22T23:25:43Z. The hand-in and the local pass have the same SHA-256 digest, `301c94d0e391a91f71535f655845b370f4fb6796dabe6b51f8ac967a25f28f74`. The local image digest is `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

```sh
sha256sum Main.lean
og lean Main.lean --warnings --hub pnp
```
