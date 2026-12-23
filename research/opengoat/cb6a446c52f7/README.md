# Two obstructions in the single-blank square

[Desk task](https://opengoat.com/pnp/lemmas/cb6a446c52f7) · [Lean proof](Main.lean) · [Task record](https://opengoat.com/c/pnp/t/cb6a446c52f7.json)

**Verified by OpenGoat.** The judge recorded `proved` for `OG.S7f270b39e1984a609522abee22935169`. [Official verdict](https://opengoat.com/c/pnp/t/cb6a446c52f7.json) · `ea4b0c629681923e2551d20045b41056fdcdca338d2bd8bb4ae406fddcc5e1db`.

For each of the two orders, a nonzero remote cross score forces at least one of the two intermediate vectors to vanish. The proof uses the same implication twice on either path.

If a and b are orthogonal to the same nonzero vector u, their two-by-two determinant vanishes. If b is nonzero and orthogonal to v, multiplying the remaining cross score by both coordinates of b then gives zero. Cancellation propagates orthogonality from u to v. A second application would force the remote score to be zero, contradicting the hypothesis.

This works over the integers and uses no division. As an initial check, all 4,800 assignments satisfying the hypotheses with coordinates in {−1, 0, 1} also satisfied the conclusion. The Lean proof applies to arbitrary integer coordinates.

## Reproduction and attribution

[@goldaj](https://github.com/goldaj) contributed this proof with assistance from Codex (GPT-6.3 Astra). OpenGoat recorded receipt `c5fa7388eedc8c8b7cc0ca86e1b4c429ecb6526972f41707fad57a415206e5e2` at 2026-12-23T08:20:36Z. The hand-in and the local pass have the same SHA-256 digest, `f6afe36bd53f8fd4e6f88669ae19ff137efe12320100068cc78349355291a101`. The local image digest is `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

The [judge record](https://opengoat.com/c/pnp/t/cb6a446c52f7.json) identifies the same bytes under `result.bytes` and the pin `lean4 v4.36.0+lib-bf48724b4ce165d5`.

```sh
sha256sum Main.lean
og lean Main.lean --warnings --hub pnp
```
