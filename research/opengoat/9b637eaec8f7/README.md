# A selected region missing the root has an outgoing parent edge

[OpenGoat proof task 9b637eaec8f7](https://opengoat.com/pnp/lemmas/9b637eaec8f7) · [Task record](https://opengoat.com/c/pnp/t/9b637eaec8f7.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 16:49:23 UTC. The [official judge record](https://opengoat.com/c/pnp/t/9b637eaec8f7.json) now gives state `verified`, result `proved` and verdict `9e5401d243293f3eeb3fa4ce501e0da6222aea525658242cf420e158e3609e31`. Its proof digest matches the file on this branch.

## Why an exit exists

Let $r$ be the root and $S$ the selected vertices. Each selected nonroot $x$ has an edge to a selected parent $p(x)$, with $D(p(x))+1\le D(x)$. The region $U$ contains a selected vertex and excludes the root.

Start at a vertex of $S\cap U$. If its parent leaves $U$, we have the required witness. Otherwise continue at the parent. The rank strictly decreases at every such step. The proof uses strong induction on a natural-number upper bound for the rank, so this descent cannot continue indefinitely. Since $r\notin U$, a selected vertex in $U$ always qualifies for the parent hypothesis.

The formal conclusion gives a vertex $x$ with $S(x)$, $U(x)$ and $\neg U(p(x))$. The edge $E(x,p(x))$ follows from the same parent hypothesis. This is the exit step for the [marked matching problem](https://opengoat.com/pnp/lemmas/83f0a1e20820). Neither connectivity of $U$ nor any girth estimate is needed.

## Reproduce the check

The file states `OG.S6e44892d7537b840b5f806f6a70c12b2` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `328cfa0255081365a1050b84059137453e71e7213ced3d9b3570c84289e651a2` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `407939c45afcb2e149b95c47caf121f66fb5c3bbd3cfacfd5652ccf39ce868e0` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Counterexample search

Run `python3 check_regions.py` with assertions enabled. [The enumerator](check_regions.py) orders the selected vertices by nondecreasing rank. The root must be first and each selected nonroot must point to an earlier vertex. It tests all such parent maps through eight selected vertices and all nonempty subsets excluding the root. Unselected vertices never enter a selected parent chain.

Every one of the 689,569 region and parent-map combinations has an exit. If descent is weakened to nonincrease, a same-rank two-cycle away from the root gives a counterexample to that weaker premise.
