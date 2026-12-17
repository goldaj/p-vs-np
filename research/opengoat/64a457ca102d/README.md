# A length-five colour test forces an integer kernel at colour 2

[Desk task](https://opengoat.com/pnp/lemmas/64a457ca102d) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/64a457ca102d.json)

**Verified by OpenGoat on 2026-12-17 UTC.** The judge recorded `proved` for `OG.S2e689298a34cb87a778c9d877fbf0ee9`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## Why ten vectors cannot fit

The task asks for a **nonzero integer vector** killed by $A_2$ or $B_2$. Suppose both kernels are trivial. View the pair of current vectors $u,w$ as the nine entries $u_i w_j$. The update $T$ for colour 2 acts on an arbitrary table $D$ by $A_2 D B_2^{\mathsf T}$. A zero output forces each intermediate column to vanish by triviality of the first kernel. Then each original row vanishes by triviality of the second. This proves cancellation over the integers and needs no inverse matrices.

Use just the ten words $b\,2^j$ with $b\in\{0,1\}$ and $0\le j\le 4$, where the exponent denotes repetition. Write $v_{j,b}$ for their tables. Each step sends $v_{j,b}$ to $v_{j+1,b}$ under the same linear map $T$. Of these ten tables, test $c\in\{0,1\}$ is nonzero only on $v_{0,c}$.

In an integer relation between the ten vectors, the two tests therefore kill both coefficients at level zero. The remaining relation has a common factor $T$. Cancel it and repeat. This proves linear independence of all ten vectors in a free module of rank nine, a contradiction.

## Lean proof map

- `on_tensor` identifies the linear update on a table of products. `cancel` proves that it has zero kernel under the two contrary assumptions.
- `peel` inducts on the number of levels in an integer relation. `obstruction` applies the rank bound.
- `advance` relates appending one letter to the left fold in the task. The final theorem obtains the two tests directly from the word specification.

The argument uses only the forward actions and scores. The task template also defines `back` and `rev`. Lean reports these two unused bindings in the supplied statement.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/64a457ca102d.json) identifies the verified proof by verdict `6b0e2473d8f74b3ee59b8a60e7e72c4cb5372f2867c1977df2f5026b58a3eadb`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `c3add95a4ce54186e681c046217e7263a4699a15f1e02359f649e98eecab60ce`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
