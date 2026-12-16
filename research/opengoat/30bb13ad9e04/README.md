# Bounding the intersection of pairwise sums by twice the rank defect

[OpenGoat proof task 30bb13ad9e04](https://opengoat.com/pnp/lemmas/30bb13ad9e04) · [Task record](https://opengoat.com/c/pnp/t/30bb13ad9e04.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 15:37:30 UTC. The [official judge record](https://opengoat.com/c/pnp/t/30bb13ad9e04.json) now gives state `verified`, result `proved` and verdict `0e179c3011b3889fe21534db03f941bf3cc2201f503a377473e130492424f97a`. Its proof digest matches the file on this branch.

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

## Reproduce the check

The file states `OG.S196e1ee2e6a5f61e85245c903f60a50a` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `a1dd105ad536bcaebb6706ed8aa3f5b4d708f49d465366e37d0df2dfba2cfc7f` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `8d5abc1ed51ad6b844dcc60760aa25b728d720f6e5a32541b754adee2a2d6ed2` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Counterexample search

Run `python3 check_intersections.py` with assertions enabled. [The independent check](check_intersections.py) puts the first two subspaces in coordinate form. Extend a basis of their intersection to bases of each space, then extend the combined list to an ambient basis. This leaves just one pair per intersection dimension. The script enumerates every possible third space for $n=0,1,2$. For each triple it tests the largest allowed $H$ and smallest allowed $d=e$.

| $n$ | Distinct third spaces | Admissible | Counts by defect $e$ in increasing order from zero |
| ---: | ---: | ---: | --- |
| 0 | 1 | 1 | 1 |
| 1 | 7 | 5 | 4, 1 |
| 2 | 651 | 478 | 256, 216, 6 |

In all 484 admissible cases the full intersection has dimension $2e$. The upper bound $\dim H\le 2e$ also held in 1,484 cases without pairwise disjointness. These are counts after fixing the coordinate pair. The Lean theorem proves the stated upper bound for all $n$.
