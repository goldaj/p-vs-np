# Breakpoints at the join of two nonempty lists

[Desk task](https://opengoat.com/pnp/lemmas/c6624eea900b) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/c6624eea900b.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.S934f366a467722a2045fff1e6334aebc`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## One new adjacent pair

For two nonempty lists of natural numbers, let $x$ be the final value on the left and $y$ the first value on the right. A breakpoint is an adjacent pair whose second value is not the successor of its first. The joined list has the sum of the two internal counts plus one exactly when $x+1 \ne y$.

The proof first isolates the effect of prepending a value to a nonempty list. Induction on the prefix before $x$ cancels the same internal pair from both counts. When the prefix is empty, the only new pair is $(x,y)$. This also covers a singleton on either side and does not assume distinct values.

This lemma accounts for one join in the block-transposition argument. The full reduction is a separate problem.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/c6624eea900b.json) has state `verified` and verdict `5dfbc983bc409bdcbc77cb8c0d53336fc51ab079c14f75b2ab6f24e4d354ee0a`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `24e69ae18360695443315eb37227940509cac37c3b0ff8e422c810e69fa33747`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
