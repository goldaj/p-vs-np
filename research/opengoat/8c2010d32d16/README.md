# A five-cell line misses a pair avoiding a prescribed vertex

[Desk task](https://opengoat.com/pnp/lemmas/8c2010d32d16) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/8c2010d32d16.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.Sfbf1adf2f1e12140f3c299feb0c274dc`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## Why one pair must be missing

Let `v` be any vertex and let `L` be any line indexed by `Fin 5`. Some two-element subset of the five vertices avoids `v` and differs from every value of `L`.

Erase `v` from the universe. Its four remaining vertices give exactly six pairs by `Finset.card_powersetCard`. If no witness existed, all six pairs would lie in the image of the line. The image has cardinality at most five, a contradiction.

The argument allows repeated entries and entries of any size. It uses no assumptions about rectangles and leaves the parent claim open.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/8c2010d32d16.json) has state `verified` and verdict `1f148dfaa7797f55e8922ff02e7e8b7e7cce2253e9aec887bc34b91a89ef0a9f`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `b712c7f85f1741323efa7b39a56c8bf9a0034f04ad15dfd57d931eacc9fccc16`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
