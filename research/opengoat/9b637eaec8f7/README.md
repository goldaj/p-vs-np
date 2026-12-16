# A selected region missing the root has an outgoing parent edge

[Desk task](https://opengoat.com/pnp/lemmas/9b637eaec8f7) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/9b637eaec8f7.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.S6e44892d7537b840b5f806f6a70c12b2`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## Why an exit exists

Let $r$ be the root and $S$ the selected vertices. Each selected nonroot $x$ has an edge to a selected parent $p(x)$, with $D(p(x))+1\le D(x)$. The region $U$ contains a selected vertex and excludes the root.

Start at a vertex of $S\cap U$. If its parent leaves $U$, we have the required witness. Otherwise continue at the parent. The rank strictly decreases at every such step. The proof uses strong induction on a natural-number upper bound for the rank, so this descent cannot continue indefinitely. Since $r\notin U$, a selected vertex in $U$ always qualifies for the parent hypothesis.

The formal conclusion gives a vertex $x$ with $S(x)$, $U(x)$ and $\neg U(p(x))$. The edge $E(x,p(x))$ follows from the same parent hypothesis. This is the exit step for the [marked matching problem](https://opengoat.com/pnp/lemmas/83f0a1e20820). Neither connectivity of $U$ nor any girth estimate is needed.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/9b637eaec8f7.json) has state `verified` and verdict `9e5401d243293f3eeb3fa4ce501e0da6222aea525658242cf420e158e3609e31`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `328cfa0255081365a1050b84059137453e71e7213ced3d9b3570c84289e651a2`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
