# Rectangle swap for a quadratic vanishing on a four-bit slice

[Desk task](https://opengoat.com/pnp/lemmas/2333a3aac909) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/2333a3aac909.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.S7af9a525b5707ccb9359d3deda9452ec`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## The rectangle swap

Let $F$ be any scalar quadratic over $\mathbb F_2$ in $m$ coordinates, allowing a constant, linear terms and a general coefficient matrix. Suppose $F$ vanishes for all four-bit inputs $(a,c,r,t)$ on

$$
aA+cC+rB+tD+arX+ctY+atU+crV.
$$

Then the two pairs of cross terms have equal polar values

$$
F(X+Y)+F(X)+F(Y)=F(U+V)+F(U)+F(V).
$$

No directions need to be distinct or independent.

## Proof by two differences

The second difference $F(w+x+y)-F(w+x)-F(w+y)+F(w)$ is independent of $w$. Expanding the quadratic gives the bilinear form

$$
P(x,y)=\sum_{i,j}q_{ij}(x_i y_j+y_i x_j).
$$

For fixed $r,t$ the four settings of $a,c$ form a parallelogram with base $w=rB+tD$ and directions $x=A+rX+tU$, $y=C+tY+rV$. Every corner has value zero, so $P(x,y)=0$.

Now take the mixed difference of this identity in $r,t$. Bilinearity cancels all terms except $P(X,Y)+P(U,V)$. This sum is zero, so the two terms agree in characteristic two. Evaluate both second differences at $w=0$ and cancel the common $F(0)$ term.

The [parent task](https://opengoat.com/pnp/lemmas/8b857f9577b9) asks for a dimension bound. This identity supplies one relation used in that problem.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/2333a3aac909.json) has state `verified` and verdict `6419c63e3d54ae0bd68b459c7377616b19b571574a89aaaeef2b353a623cbc37`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `a525974d8ad89270503a811aaba6ea9806cde699dee57e3cf39a05fa4a35d086`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
