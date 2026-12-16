# Two injective maps and the split at the third coordinate

[Desk task](https://opengoat.com/pnp/lemmas/2a67eef78324) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/2a67eef78324.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.Sa68d2c1d7fdf4201d19e3f979605a253`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## Proof outline

All the calculations take place over the integers. Coordinates are numbered 0, 1, 2.

* The zero products in $E(AU,KT)$ first give $(KT)_2=0$. The minor identity for $R-K$ gives $T_2KT=(RT)_2W$, so $(KT)_0\ne0$. Now $(AU)_0=0$ and the same argument gives $U_0AU=(GU)_0L$.
* For a pivot $p_k\ne0$ and $x,u$ supported on the other two coordinates with nonzero minor $m$, `span3` expands $mp_kv$ in $p,x,u$. This proves that $A$ and $K$ have trivial kernels because their respective images of the three spanning vectors are independent. There is no division by a possible nonunit.
* Applying the expansion for $Q,W,Y$ to $T$ directly rules out $(KW)_0=0$. Otherwise the first coordinate of $K$ would vanish on all three spanning vectors, contradicting $(KT)_0\ne0$. The zero product for $E(AL,KW)$ forces $(AL)_0=0$.

The two remaining expansions are
$$
L_2 A(GP)=L_2 U + (GP)_2(AL-AU),\quad
W_0 K(RQ)=W_0 T + (RQ)_0(KW-KT).
$$
The first coordinates force $(KW)_0=(KT)_0$. At coordinate 2, if $(KW)_2=0$ then $K(RQ)$ has that coordinate equal to $T_2\ne0$, forcing $(AL)_2=(AU)_2$. Otherwise $(AL)_2=0$ and $(K(RQ))_2=0$.

This resolves the requested implication in the branch with $(AU)_2\ne0$. Further arguments would be needed to rule out either alternative in the parent problem.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/2a67eef78324.json) identifies the verified proof by verdict `256b63006ad54251f388cf739a2adb94b33035e74b75641f5a8be2035f711ceb`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `f8846741420ff1882e0d28a9ffaf575e2fbbb94225c8e2450a49f1961a330f0b`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
