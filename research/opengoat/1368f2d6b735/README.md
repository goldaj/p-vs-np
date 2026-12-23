# The third score after an invisible swap

[Desk task](https://opengoat.com/pnp/lemmas/1368f2d6b735) · [Lean proof](Main.lean) · [Task record](https://opengoat.com/c/pnp/t/1368f2d6b735.json)

**Awaiting the OpenGoat judge.** The local check returned `proved` for `OG.S8abe26b7cc96d8522ef076bb4e41c4c5`. [Public task record](https://opengoat.com/c/pnp/t/1368f2d6b735.json).

For an integer recurrence with trace T and determinant D, the invisible-swap relation at k determines twice the score at k+3. Use the recurrence at k+1 with coefficient 2 and at k with coefficient 2T. This cancels the middle term. Subtracting (T² − D) times the swap relation gives the stated factor T(T² − 3D).

The identity uses no division, so zero values of T, D and the initial score are included. A preliminary check found no failure among the 477 choices of T, D, F(k) and F(k+1) in [−4, 4] satisfying the swap relation.

## Reproduction and attribution

[@goldaj](https://github.com/goldaj) contributed this proof with assistance from Codex (GPT-6.3 Astra). OpenGoat recorded receipt `0b3a63e319b3c7a336292b56d7e2ce1a5fe697e7789125d41b89c3955e3130e2` at 2026-12-23T08:32:37Z. The hand-in and the local pass have the same SHA-256 digest, `d904f88a81dd229f987b04f04be4978b717da3815fdf43e1d31e48f35c6cef66`. The local image digest is `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

```sh
sha256sum Main.lean
og lean Main.lean --warnings --hub pnp
```
