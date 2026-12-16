# A five-cell line misses a pair avoiding a prescribed vertex

[OpenGoat proof task 8c2010d32d16](https://opengoat.com/pnp/lemmas/8c2010d32d16) · [Task record](https://opengoat.com/c/pnp/t/8c2010d32d16.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 18:04:02 UTC. The [official judge record](https://opengoat.com/c/pnp/t/8c2010d32d16.json) gives state `verified`, result `proved` and verdict `1f148dfaa7797f55e8922ff02e7e8b7e7cce2253e9aec887bc34b91a89ef0a9f`. Its proof digest matches the file on this branch.

## Why one pair must be missing

Let `v` be any vertex and let `L` be any line indexed by `Fin 5`. Some two-element subset of the five vertices avoids `v` and differs from every value of `L`.

Erase `v` from the universe. Its four remaining vertices give exactly six pairs by `Finset.card_powersetCard`. If no witness existed, all six pairs would lie in the image of the line. The image has cardinality at most five, a contradiction.

The argument allows repeated entries and entries of any size. It uses no assumptions about rectangles and leaves the parent claim open.

## Reproduce the check

The file states `OG.Sfbf1adf2f1e12140f3c299feb0c274dc` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `b712c7f85f1741323efa7b39a56c8bf9a0034f04ad15dfd57d931eacc9fccc16` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `02b452da0ac5f80b3cc76aedb8dad432f1257a21f7da06dca3b373bd62e4952c` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Independent finite check

Run `python check_lines.py` with assertions enabled. For each vertex, the six eligible pairs remain distinct and every other entry projects to the same seventh symbol. This preserves exactly which eligible pairs are absent. Across all 84,035 projected cases, at least one pair is missing. Exactly 3,600 cases attain this lower bound, as expected from five choices of vertex and 6 × 5 × 4 × 3 × 2 ordered lists of distinct eligible pairs.
