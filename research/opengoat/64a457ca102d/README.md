# A length-five colour test forces an integer kernel at colour 2

[OpenGoat proof task 64a457ca102d](https://opengoat.com/pnp/lemmas/64a457ca102d) · [Task record](https://opengoat.com/c/pnp/t/64a457ca102d.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 17 December 2026 at 02:28:50 UTC. The [official judge record](https://opengoat.com/c/pnp/t/64a457ca102d.json) gives result `proved` and verdict `6b0e2473d8f74b3ee59b8a60e7e72c4cb5372f2867c1977df2f5026b58a3eadb`. Its proof digest matches the file on this branch.

## Why ten vectors cannot fit

The task asks for a **nonzero integer vector** killed by $A_2$ or $B_2$. Suppose both kernels are trivial. View the pair of current vectors $u,w$ as the nine entries $u_i w_j$. The update $T$ for colour 2 acts on an arbitrary table $D$ by $A_2 D B_2^{\mathsf T}$. A zero output forces each intermediate column to vanish by triviality of the first kernel. Then each original row vanishes by triviality of the second. This proves cancellation over the integers and needs no inverse matrices.

Use just the ten words $b\,2^j$ with $b\in\{0,1\}$ and $0\le j\le 4$, where the exponent denotes repetition. Write $v_{j,b}$ for their tables. Each step sends $v_{j,b}$ to $v_{j+1,b}$ under the same linear map $T$. Of these ten tables, test $c\in\{0,1\}$ is nonzero only on $v_{0,c}$.

In an integer relation between the ten vectors, the two tests therefore kill both coefficients at level zero. The remaining relation has a common factor $T$. Cancel it and repeat. This proves linear independence of all ten vectors in a free module of rank nine, a contradiction.

## Lean proof map

- `on_tensor` identifies the linear update on a table of products. `cancel` proves that it has zero kernel under the two contrary assumptions.
- `peel` inducts on the number of levels in an integer relation. `obstruction` applies the rank bound.
- `advance` relates appending one letter to the left fold in the task. The final theorem obtains the two tests directly from the word specification.

The argument uses only the forward actions and scores. The task template also defines `back` and `rev`. Lean reports these two unused bindings in the supplied statement.

## Reproduce the check

The file states `OG.S2e689298a34cb87a778c9d877fbf0ee9` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `c3add95a4ce54186e681c046217e7263a4699a15f1e02359f649e98eecab60ce` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `6eb30a190e69926855b6a1e1f29d73069cf63a88729b83b9bcdd19faff51fc2c` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Independent checks

Run `python check_kernel.py` with standard Python. In one example all left updates project onto the letter coordinate and the right updates are identities. In the other example the factors are swapped. The inputs have all entries one, and each score reads its corresponding diagonal entry. Together these give 2,184 word and colour checks, including the empty word. Both sides of the conclusion can occur separately. A further 729 tests use nonsymmetric matrices to check the order of factors in the update.
