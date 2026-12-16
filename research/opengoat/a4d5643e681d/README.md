# Predecessor counts strictly rank one-way reachability

[Desk task](https://opengoat.com/pnp/lemmas/a4d5643e681d) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/a4d5643e681d.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.Sdb49422a4b5ad29167299e7486a1e34a`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## The rank

Let $r$ be any reflexive, transitive relation on the $2n$ literals. For each literal $v$, count all its predecessors, including $v$ itself.

$$
P(v)=\{w:r(w,v)\},\qquad p(v)=|P(v)|.
$$

If $r(v,w)$, transitivity sends every member of $P(v)$ to $P(w)$. If $r(w,v)$ fails, the target $w$ itself witnesses the strict inclusion. Reflexivity puts $w$ in $P(w)$, and lack of a return path excludes it from $P(v)$. Hence $p(v)+1\le p(w)$ for every one-way edge.

Mutually reachable literals have the same rank. Unrelated components can tie. The statement needs no assumption about how negation acts on the relation and allows $n=0$. It proves the ranking step in the [rainbow extension problem](https://opengoat.com/pnp/lemmas/d37bc5229545).

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/a4d5643e681d.json) has state `verified` and verdict `8fc954542f4cf93344da00e148775670e1c2ee7d254c2c60cbc5f7c5cbd91e8d`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `e53d096555824254d2cb1d03f7d3478753e55acd91eca025cea6008a7d7d4d29`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
