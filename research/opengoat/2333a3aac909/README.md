# Rectangle swap for a quadratic vanishing on a four-bit slice

[OpenGoat proof task 2333a3aac909](https://opengoat.com/pnp/lemmas/2333a3aac909) · [Task record](https://opengoat.com/c/pnp/t/2333a3aac909.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 15:19:27 UTC. The [official judge record](https://opengoat.com/c/pnp/t/2333a3aac909.json) now gives state `verified`, result `proved` and verdict `6419c63e3d54ae0bd68b459c7377616b19b571574a89aaaeef2b353a623cbc37`. Its proof digest matches the file on this branch.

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

## Reproduce the check

The file states `OG.S7af9a525b5707ccb9359d3deda9452ec` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `a525974d8ad89270503a811aaba6ea9806cde699dee57e3cf39a05fa4a35d086` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `4cada7c95b295bc8ecc2b2dc66a8518903aedf4df4f3b094500c6ab3f5d10c25` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Independent parity check

Run `python check_parities.py`. One coordinate of the four-bit map is specified by eight coefficient bits. The script constructs all 256 truth tables and tests the parity of every ordered product, including diagonal terms. It checks all 65,536 ordered pairs against the predicted cross terms. Of these, 34,816 have parity zero and 30,720 have parity one.

The check works one monomial at a time. The parity of the values of $w_iw_j$ on the sixteen inputs is $X_iY_j+Y_iX_j+U_iV_j+V_iU_j$. Constant and linear terms have even parity. This gives another way to see the cancellation without assuming a symmetric matrix.
