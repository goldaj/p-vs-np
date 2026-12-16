# Breakpoints at the join of two nonempty lists

[OpenGoat proof task c6624eea900b](https://opengoat.com/pnp/lemmas/c6624eea900b) · [Task record](https://opengoat.com/c/pnp/t/c6624eea900b.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 18:20:58 UTC. The [official judge record](https://opengoat.com/c/pnp/t/c6624eea900b.json) now gives state `verified`, result `proved` and verdict `5dfbc983bc409bdcbc77cb8c0d53336fc51ab079c14f75b2ab6f24e4d354ee0a`. Its proof digest matches the file on this branch.

## One new adjacent pair

For two nonempty lists of natural numbers, let $x$ be the final value on the left and $y$ the first value on the right. A breakpoint is an adjacent pair whose second value is not the successor of its first. The joined list has the sum of the two internal counts plus one exactly when $x+1 \ne y$.

The proof first isolates the effect of prepending a value to a nonempty list. Induction on the prefix before $x$ cancels the same internal pair from both counts. When the prefix is empty, the only new pair is $(x,y)$. This also covers a singleton on either side and does not assume distinct values.

This lemma accounts for one join in the block-transposition argument. The full reduction is a separate problem.

## Reproduce the check

The file states `OG.S934f366a467722a2045fff1e6334aebc` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `24e69ae18360695443315eb37227940509cac37c3b0ff8e422c810e69fa33747` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `9337785c41a2dc7b0a5bbb53da8eebc2e15a5dcc30421554bae1059012c350ee` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Finite search for counterexamples

Run `python check_joins.py`. Each prefix and suffix ranges over the 85 words of length zero through three over $\{0,1,2,3\}$, independently of the endpoints. Across 115,600 joins, 21,675 contribute zero new breakpoints and 93,925 contribute one. The Lean proof applies to arbitrary lengths and natural numbers.
