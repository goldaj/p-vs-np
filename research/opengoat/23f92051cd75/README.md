# Two private columns force two strict increases in the union

[Desk task](https://opengoat.com/pnp/lemmas/23f92051cd75) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/23f92051cd75.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.S1a2133470d086caa908c8083983c2c2b`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## Two strict inclusions

Let $X,Y,Z$ be column sets in a five-column universe. Suppose $Y$ has a column outside $X\cup Z$ and $Z$ has a column outside $X\cup Y$. Then

$$
|X|+2\le |X\cup Y\cup Z|.
$$

The first private column forces $X\subsetneq X\cup Y$. The second forces $X\cup Y\subsetneq X\cup Y\cup Z$. Each strict inclusion adds at least one column. The bound is attained, for example, by three disjoint singletons.

The [weak Hall rectangle question](https://opengoat.com/pnp/lemmas/47fa7955b92d) motivates the hypotheses. The proof uses only the two non-containment conditions and does not require the column sets to be disjoint.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/23f92051cd75.json) has state `verified` and verdict `488a36a614006d8dc41f5081b5b86b95abd5c6e643854d894fcb12835e7a0611`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `228094c5e007b73a438e731331376160173e49d6b84d376e7c1fb8b32a494cc8`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
