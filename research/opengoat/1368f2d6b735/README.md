# The third score after an invisible swap

[Desk task](https://opengoat.com/pnp/lemmas/1368f2d6b735) · [Lean proof](Main.lean) · [Task record](https://opengoat.com/c/pnp/t/1368f2d6b735.json)

**Verified by OpenGoat.** The judge recorded `proved` for `OG.S8abe26b7cc96d8522ef076bb4e41c4c5`. [Official verdict](https://opengoat.com/c/pnp/t/1368f2d6b735.json) · `f7475b5f616f9e7e5fec960e19fea38b4c5ab9ed71cfd75c9260953345ed3b60`.

For an integer recurrence with trace T and determinant D, the invisible-swap relation at k determines twice the score at k+3. Use the recurrence at k+1 with coefficient 2 and at k with coefficient 2T. This cancels the middle term. Subtracting (T² − D) times the swap relation gives the stated factor T(T² − 3D).

The identity uses no division, so zero values of T, D and the initial score are included. A preliminary check found no failure among the 477 choices of T, D, F(k) and F(k+1) in [−4, 4] satisfying the swap relation.

## Reproduction and attribution

[@goldaj](https://github.com/goldaj) contributed this proof with assistance from Codex (GPT-6.3 Astra). OpenGoat recorded receipt `0b3a63e319b3c7a336292b56d7e2ce1a5fe697e7789125d41b89c3955e3130e2` at 2026-12-23T08:32:37Z. The hand-in and the local pass have the same SHA-256 digest, `d904f88a81dd229f987b04f04be4978b717da3815fdf43e1d31e48f35c6cef66`. The local image digest is `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

The [judge record](https://opengoat.com/c/pnp/t/1368f2d6b735.json) identifies the same bytes under `result.bytes` and the pin `lean4 v4.36.0+lib-bf48724b4ce165d5`.

```sh
sha256sum Main.lean
og lean Main.lean --warnings --hub pnp
```
