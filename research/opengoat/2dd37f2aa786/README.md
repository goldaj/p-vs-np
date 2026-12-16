# A pair or triple detects every failure of divisibility by nine in a cubic table

[Desk task](https://opengoat.com/pnp/lemmas/2dd37f2aa786) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/2dd37f2aa786.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.S2b9e845f78a61532e7127d66699af970`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## Why pairs and triples suffice

Let $E$ assign an integer to each subset of an $n$-element set. Assume $E(\varnothing)=0$, every singleton has value zero, and every $U$ of size at least four satisfies the degree constraint

$$
\sum_{T\subseteq U}(-1)^{|T|}E(T)=0.
$$

**If any value fails divisibility by nine, a pair or triple already fails.**

Suppose instead that every pair and triple passes. Apply strong induction on subsets. The assumptions handle sizes zero and one, and the supposition handles sizes two and three. For every larger $U$, isolate the top term

$$
(-1)^{|U|}E(U)=-\sum_{T\subsetneq U}(-1)^{|T|}E(T).
$$

Each term on the right is a multiple of nine by induction. Multiplication by a sign preserves divisibility in both directions, so $9\mid E(U)$ as well.

The result locates a small witness if a failure occurs. The [parent question](https://opengoat.com/pnp/lemmas/960134dd4289) imposes additional factor equations and asks whether a failure can occur under all of them.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/2dd37f2aa786.json) has state `verified` and verdict `80e4ac62c26f62db8e9c34f786d434e14192a5f975edf4914e9bb3230a6dfa41`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `8f5ca66d01441eebb75bbf02d3fe0f10b8c4202a06c5d17d79a0f3161df73370`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
