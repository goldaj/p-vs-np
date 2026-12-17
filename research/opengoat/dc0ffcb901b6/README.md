# Triangular scores with shared first factors

[OpenGoat proof task dc0ffcb901b6](https://opengoat.com/pnp/lemmas/dc0ffcb901b6) · [Task record](https://opengoat.com/c/pnp/t/dc0ffcb901b6.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 17 December 2026 at 00:19:46 UTC. The [official judge record](https://opengoat.com/c/pnp/t/dc0ffcb901b6.json) gives result `proved` and verdict `e824fae2f47d476f478648880c0d274dab3d0fec3ba169ad0d02953c4dfc2171`. Its proof digest matches the file on this branch.

## Dimension obstruction

Let $J$ be the joint span of the two sequences $s,w$, let $D$ be the span of their shared first factors $u_i$, and write $d=\dim D$. Both sequences lie in the given subspace $H$ of the nine-dimensional rational state space. Under the triangular and quiet score hypotheses in the statement,

$$
m+d \le \dim J \le \min(3d,\dim H).
$$

The proof establishes the [joint-span bound](https://opengoat.com/pnp/lemmas/99498938eead) directly within the file. At stage $i$, first add $w_i$ to the previous joint span, then $s_i$. The triangular functional $f_i$ vanishes on the enlarged span before $s_i$ and detects $s_i$, giving one dimension at every stage. Whenever $u_i$ is new, take a coordinate slice on which the second factor of $w_i$ is nonzero. This would recover a nonzero multiple of $u_i$ inside the previous first-factor span if $w_i$ were already in the previous joint span. Hence each increase of the first-factor rank gives another dimension.

For the other inequality, pack three vectors of $D$ as the columns of a matrix, or as the rows in the opposite tensor order. Flattening this matrix is a linear map from $D^3$. For a generator with factors $u_i,v$, use the three vectors $v_j u_i$. This covers both sequences, hence their joint span, in either order. The range has dimension at most $3d$. Containment in $H$ follows separately from the pointwise hypotheses.

Eliminating $d$ gives $m\le 2d$, then **$3m\le 2\dim H$**. No division or nonzero rank assumption is needed.

## Reproduce the check

The file states `OG.Sd4efe99e6dfcf2bff99697dd6d03dfae` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `1a3876caeafe7f04a0b802e0d4547500102781a92ca3aa0346d6df71ac2ad992` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `29f1b74d87c1b4fc56ab32f73d3178dc2db55696191fee7456a2269df5803e39` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## A sharpness check

Take $d$ distinct standard basis vectors in the first factor, for $0\le d\le3$. For each one, include two $s$ vectors by pairing it with the first two standard basis vectors of the other factor. For both companions $w$ use the third basis vector. Coordinate functionals selecting each $s$ satisfy triangularity and annihilate every companion. Taking $H$ to be the joint span gives $m=2d$ and $\dim H=3d$. Transpose the construction for the other tensor order. This example illustrates the bound and is separate from the hand-in.
