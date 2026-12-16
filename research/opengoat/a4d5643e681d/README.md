# Predecessor counts strictly rank one-way reachability

[OpenGoat proof task a4d5643e681d](https://opengoat.com/pnp/lemmas/a4d5643e681d) · [Task record](https://opengoat.com/c/pnp/t/a4d5643e681d.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 16:32:24 UTC. The [official judge record](https://opengoat.com/c/pnp/t/a4d5643e681d.json) now gives state `verified`, result `proved` and verdict `8fc954542f4cf93344da00e148775670e1c2ee7d254c2c60cbc5f7c5cbd91e8d`. Its proof digest matches the file on this branch.

## The rank

Let $r$ be any reflexive, transitive relation on the $2n$ literals. For each literal $v$, count all its predecessors, including $v$ itself.

$$
P(v)=\{w:r(w,v)\},\qquad p(v)=|P(v)|.
$$

If $r(v,w)$, transitivity sends every member of $P(v)$ to $P(w)$. If $r(w,v)$ fails, the target $w$ itself witnesses the strict inclusion. Reflexivity puts $w$ in $P(w)$, and lack of a return path excludes it from $P(v)$. Hence $p(v)+1\le p(w)$ for every one-way edge.

Mutually reachable literals have the same rank. Unrelated components can tie. The statement needs no assumption about how negation acts on the relation and allows $n=0$. It proves the ranking step in the [rainbow extension problem](https://opengoat.com/pnp/lemmas/d37bc5229545).

## Reproduce the check

The file states `OG.Sdb49422a4b5ad29167299e7486a1e34a` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `e53d096555824254d2cb1d03f7d3478753e55acd91eca025cea6008a7d7d4d29` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `f35e5e511bcfabae302b79de188b447703a0b477d82b3a7353ec9c8515889728` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Counterexample search

Run `python3 check_preorders.py` with assertions enabled. [The enumerator](check_preorders.py) extends a preorder by one new reflexive point, considering every allowed choice of incoming and outgoing edges. Restriction to the old points is unique. The new predecessor set must be downward closed, the successor set upward closed, and all old pairs joined through the new point must already be related. These three tests account for every possible new transitivity constraint.

| Variables | Labelled preorders | Ordered pairs reachable one way only |
|---:|---:|---:|
| 0 | 1 | 0 |
| 1 | 4 | 2 |
| 2 | 355 | 1,200 |
| 3 | 209,527 | 1,723,620 |

The script independently checks reflexivity, transitivity and both rank inequalities on each relation. The general proof is in Lean.
