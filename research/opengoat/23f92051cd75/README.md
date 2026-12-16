# Two private columns force two strict increases in the union

[OpenGoat proof task 23f92051cd75](https://opengoat.com/pnp/lemmas/23f92051cd75) · [Task record](https://opengoat.com/c/pnp/t/23f92051cd75.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 15:06:30 UTC. The [official judge record](https://opengoat.com/c/pnp/t/23f92051cd75.json) now gives state `verified`, result `proved` and verdict `488a36a614006d8dc41f5081b5b86b95abd5c6e643854d894fcb12835e7a0611`. Its proof digest matches the file on this branch.

## Two strict inclusions

Let $X,Y,Z$ be column sets in a five-column universe. Suppose $Y$ has a column outside $X\cup Z$ and $Z$ has a column outside $X\cup Y$. Then

$$
|X|+2\le |X\cup Y\cup Z|.
$$

The first private column forces $X\subsetneq X\cup Y$. The second forces $X\cup Y\subsetneq X\cup Y\cup Z$. Each strict inclusion adds at least one column. The bound is attained, for example, by three disjoint singletons.

The [weak Hall rectangle question](https://opengoat.com/pnp/lemmas/47fa7955b92d) motivates the hypotheses. The proof uses only the two non-containment conditions and does not require the column sets to be disjoint.

## Reproduce the check

The file states `OG.S1a2133470d086caa908c8083983c2c2b` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `228094c5e007b73a438e731331376160173e49d6b84d376e7c1fb8b32a494cc8` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `1d1daab74f5e9b84eebb59839f2c46a368f9285e351694ae67b4b00fe668bebc` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Exhaustive check

Run `python check_columns.py` to test all 32,768 ordered triples of subsets. Of these, 6,930 satisfy both hypotheses and 2,500 attain equality. As a cross-check, the admissible count is $8^5-2\cdot7^5+6^5$ by inclusion-exclusion. Each of the two private-column patterns must occur at least once.
