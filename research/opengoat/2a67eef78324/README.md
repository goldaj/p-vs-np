# Two injective maps and the split at the third coordinate

[OpenGoat proof task 2a67eef78324](https://opengoat.com/pnp/lemmas/2a67eef78324) · [Task record](https://opengoat.com/c/pnp/t/2a67eef78324.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 20:31:30 UTC. The [official judge record](https://opengoat.com/c/pnp/t/2a67eef78324.json) gives result `proved` and verdict `256b63006ad54251f388cf739a2adb94b33035e74b75641f5a8be2035f711ceb`. Its proof digest matches the file on this branch.

The task owner then accepted the result and reported that it superseded both planned subcases `3f53dac26dc4` and `9fecdd429dac`.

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

## Reproduce the check

The file states `OG.Sa68d2c1d7fdf4201d19e3f979605a253` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `f8846741420ff1882e0d28a9ffaf575e2fbbb94225c8e2450a49f1961a330f0b` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `4b19a4952c7910648fa05c59491360ebfd67f1ea1154ca15a91e159eff08f6e2` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Finite checks

`python3 check_coordinates.py` verifies 46,656 integer expansions across both coordinate orders. It also tests the last scalar split on small nonzero coefficients after enforcing divisibility and both zero products. The first alternative occurs 4,096 times and the second 2,688 times in this test. These are local equations. The script makes no assumption that the sampled tuples extend to full relations $D$ and $E$.
