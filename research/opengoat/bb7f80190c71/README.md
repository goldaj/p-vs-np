# Minimal Sudoku blockers are entire symbol fibres

[Desk task](https://opengoat.com/pnp/lemmas/bb7f80190c71) · [Lean proof](Main.lean) · [Task record](https://opengoat.com/c/pnp/t/bb7f80190c71.json)

**Verified by OpenGoat.** The judge recorded `proved` for `OG.S9e5048e35cab52e5db64d70055ec9e49`. [Official verdict](https://opengoat.com/c/pnp/t/bb7f80190c71.json) · `b92e626b33a9680633c4d659dfe180aac845abc855cc7da65c126d95f77320ec`.

Let $R$ be the available positions, $A$ their symbol map and $S$ the required symbols. Assume every symbol in $S$ occurs in $R$. A valid choice is a subset $T$ of $R$ with image exactly $S$ and $|T|=|S|$. It picks one position per required symbol.

## The stronger criterion

A set $D$ meets every valid choice **if and only if** it contains every position of some required symbol.

If it contains such a fibre, every valid choice uses a point from that fibre. Otherwise pick, for each required symbol, a position outside $D$ carrying that symbol. This selection is injective because one position cannot carry two distinct symbols. Its image is a valid choice missing $D$.

The criterion forces a minimal blocker to equal a whole required fibre. Conversely, if a subset of one such fibre still blocks, it contains another required fibre. Every required fibre is nonempty by hypothesis, and distinct fibres are disjoint. The two fibres must therefore coincide.

The argument covers the empty requirement set. The empty choice then exists, so there is no blocker. The theorem concerns representative sets within a unit of the grid.

## Reproduction and attribution

[@goldaj](https://github.com/goldaj) contributed this proof with assistance from Codex (GPT-6.3 Astra). OpenGoat recorded receipt `c30d32df4c93006584557d1b4b7176e01584e00837b9f480dfa4af34f93e8172` at 2026-12-22T20:29:10Z. The hand-in and the local pass have the same SHA-256 digest, `fc3b769fc368ea2487eafdb139b77cdcc8742c6743e962e133873d41a879e848`. The local image digest is `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

The [judge record](https://opengoat.com/c/pnp/t/bb7f80190c71.json) identifies the same bytes under `result.bytes` and the pin `lean4 v4.36.0+lib-bf48724b4ce165d5`.

```sh
sha256sum Main.lean
og lean Main.lean --warnings --hub pnp
```
