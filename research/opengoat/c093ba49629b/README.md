# When a renamed read and an earlier store share a slot

[OpenGoat proof task c093ba49629b](https://opengoat.com/pnp/lemmas/c093ba49629b) · [Task record](https://opengoat.com/c/pnp/t/c093ba49629b.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 22:12:53 UTC. The [official judge record](https://opengoat.com/c/pnp/t/c093ba49629b.json) gives result `proved` and verdict `906d3fecb7ff55437a18ffaf3984428228433ec391bb097d5d9e109ceab4ee34`. Its proof digest matches the file on this branch.

## Exact equivalence

Fix a read at time $i$ and an earlier store at $j$. Under the renaming hypotheses,

$$
b(j)=b(i) \quad\Longleftrightarrow\quad j\text{ is the last store to }a(i)\text{ strictly before }i.
$$

The read gives a witness $u$ with $b(i)=u$. The store rule gives $b(j)=j$. If the renamed slots coincide then $j=u$ and the witness supplies every conjunct. Conversely, if $j$ is also a last writer, $j>u$ would contradict the absence of a later matching store after $u$, and $j<u$ would contradict the same property for $j$. Antisymmetry gives equality.

Other old addresses may be written between the writer and the read. No injectivity of the old address map or separate exclusivity assumption on reads and stores is used. This is the writer-identification step of the scratch-slot renaming argument.

## Reproduce the check

The file states `OG.S9a3cb1e91a7725e8fd6eb653907bfcc2` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `b24f3cf786f2a7428c5284421fda0e900ed5f48c419f1a002ff1a556f13d8d1b` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `82624ed02fc52044bd6ec818b50eb9a97b46991d58e584ee7861854122ae711c` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Counterexample search

`python test_slots.py` enumerates binary old addresses and store predicates through six positions. It varies the distinguished read and its assigned slot from zero through the trace length, respecting the store rule even at the read position. Of 208,744 candidates, 6,738 satisfy the read witness condition. They yield 13,630 earlier stores, including exactly 6,738 equalities of renamed slots. No case violates the equivalence. The submitted proof covers all natural lengths and addresses.
