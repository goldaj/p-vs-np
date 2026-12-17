# Triangular scores with shared first factors

[Desk task](https://opengoat.com/pnp/lemmas/dc0ffcb901b6) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/dc0ffcb901b6.json)

**Verified by OpenGoat on 2026-12-17 UTC.** The judge recorded `proved` for `OG.Sd4efe99e6dfcf2bff99697dd6d03dfae`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## Dimension obstruction

Let $J$ be the joint span of the two sequences $s,w$, let $D$ be the span of their shared first factors $u_i$, and write $d=\dim D$. Both sequences lie in the given subspace $H$ of the nine-dimensional rational state space. Under the triangular and quiet score hypotheses in the statement,

$$
m+d \le \dim J \le \min(3d,\dim H).
$$

The proof establishes the [joint-span bound](https://opengoat.com/pnp/lemmas/99498938eead) directly within the file. At stage $i$, first add $w_i$ to the previous joint span, then $s_i$. The triangular functional $f_i$ vanishes on the enlarged span before $s_i$ and detects $s_i$, giving one dimension at every stage. Whenever $u_i$ is new, take a coordinate slice on which the second factor of $w_i$ is nonzero. This would recover a nonzero multiple of $u_i$ inside the previous first-factor span if $w_i$ were already in the previous joint span. Hence each increase of the first-factor rank gives another dimension.

For the other inequality, pack three vectors of $D$ as the columns of a matrix, or as the rows in the opposite tensor order. Flattening this matrix is a linear map from $D^3$. For a generator with factors $u_i,v$, use the three vectors $v_j u_i$. This covers both sequences, hence their joint span, in either order. The range has dimension at most $3d$. Containment in $H$ follows separately from the pointwise hypotheses.

Eliminating $d$ gives $m\le 2d$, then **$3m\le 2\dim H$**. No division or nonzero rank assumption is needed.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/dc0ffcb901b6.json) identifies the verified proof by verdict `e824fae2f47d476f478648880c0d274dab3d0fec3ba169ad0d02953c4dfc2171`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `1a3876caeafe7f04a0b802e0d4547500102781a92ca3aa0346d6df71ac2ad992`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
