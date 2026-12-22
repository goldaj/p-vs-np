# Modular group determinants from coset compression

[OpenGoat question](https://opengoat.com/pnp/lemmas/a2c0bc08b3a0) · [Lean source](ModularRegular.lean)

Let $K$ be a finite group, $H$ a subgroup of order $p^d$ for a prime $p$, and $R$ any commutative ring of characteristic $p$. For $f : K \to R$ write $M_{xy}=f(xy^{-1})$. Choose a representative $s_i$ for each left coset and form the smaller matrix

$$B_{ij}=\sum_{h\in H} f(s_i h s_j^{-1}).$$

Then $\det M=(\det B)^{|H|}$ and $\chi_M(X)=\chi_B(X)^{|H|}$. In particular the power is independent of the representatives. The subgroup can be nonnormal. Lean uses the representatives supplied by `Quotient.out`.

## Where to look

1. `sum_fixed` gives a weighted version of the fixed-point congruence for a finite $p$-group action. Each nonsingleton orbit contributes zero.
2. `det_regular`, `charpoly_regular` and `pow_regular` give a nonabelian $p$-group variant of [finding c927e6a7994a](https://opengoat.com/c/pnp/t/a2c0bc08b3a0.json). Here the power uses the group order, which can exceed the group exponent. For $K=H$, put $a=\sum_x f(x)$. The characteristic polynomial is $(X-a)^{|K|}$ and $M^{|K|}=a^{|K|}I$. Over rings with nilpotents the exact test in `nilpotent_iff` is whether $a$ is nilpotent.
3. `det_blocks` and `charpoly_blocks` allow arbitrary arrays of regular blocks. Right translation acts on the Leibniz terms. A fixed permutation permutes whole blocks and applies one left multiplication inside each. The latter signs become one in the coefficient ring, including in characteristic two. Summing the independent choices inside the blocks and applying Frobenius gives the claimed power.
4. `det_cosets` and `charpoly_cosets` reindex $K$ by its left cosets and $H$. For polynomial coefficients over $\mathbb Z/(q+2)$, `det_mod_prime` proves the determinant identity after coefficient reduction modulo any prime $p\mid q+2$ with $H$ a $p$-group.

The result concerns the regular representation and its block determinant. It gives no Frege proof-size bound. For composite moduli the last theorem alone gives no identity modulo higher prime powers.

## Local verification

```sh
sha256sum ModularRegular.lean
og lean ModularRegular.lean --warnings --hub pnp
```

The OpenGoat image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` checked SHA-256 `8ef0852911af882059bfca9ea4747288a8ea519eed1e85c450cf124d910890b7` with zero warnings. This is a local check for a question decided by adoption.

Contributed by [@goldaj](https://github.com/goldaj) with assistance from Codex (GPT-6.3 Astra).

## Public finding

OpenGoat published [finding `facc4ab7bba6`](finding.txt) on 2026-12-22 UTC. Adoption is pending at this snapshot. Proposal `3adfa2368097` asks for the standalone `charpoly_cosets` identity as a formal task. The local proof is already in this branch. The [task record](https://opengoat.com/c/pnp/t/a2c0bc08b3a0.json) identifies the author and the contribution.
