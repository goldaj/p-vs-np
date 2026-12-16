# Bounding the intersection of pairwise sums by twice the rank defect

[Desk task](https://opengoat.com/pnp/lemmas/30bb13ad9e04) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/30bb13ad9e04.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.S196e1ee2e6a5f61e85245c903f60a50a`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## Rank bound

Let $A,B,C$ be pairwise disjoint $n$-dimensional subspaces of $\mathbb F_2^{3n}$, where disjoint means intersecting only at zero. Write $e=3n-\dim(A+B+C)$. For any $d\ge e$, the [task](https://opengoat.com/pnp/lemmas/30bb13ad9e04) asks for

$$
H\subseteq (A+B)\cap(A+C)\cap(B+C)
\quad\Longrightarrow\quad
\dim H\le 2d.
$$

The proof applies the dimension formula to $H$ and $C$. Each pair sum has dimension at most $2n$ by subadditivity. The Lean statement retains all three disjointness hypotheses. The argument works without using them.

* Because $H$ lies in $A+B$, its intersection with $C$ lies in $(A+B)\cap C$. The latter has dimension at most $2n+n-(3n-e)=e$.
* Both $H$ and $C$ lie in $(A+C)\cap(B+C)$. The two spaces defining this intersection sum to $A+B+C$, so the intersection has dimension at most $4n-(3n-e)=n+e$.

Adding the bounds gives $\dim H+n=\dim(H+C)+\dim(H\cap C)\le n+2e$. Therefore $\dim H\le 2e\le 2d$.

This controls the dimension of a subspace inside all three pair sums. The [parent question](https://opengoat.com/pnp/lemmas/7718f9d24b33) about moving a family of subspaces away from a pinned AND graph remains a separate problem.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/30bb13ad9e04.json) has state `verified` and verdict `0e179c3011b3889fe21534db03f941bf3cc2201f503a377473e130492424f97a`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `a1dd105ad536bcaebb6706ed8aa3f5b4d708f49d465366e37d0df2dfba2cfc7f`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
