# When a renamed read and an earlier store share a slot

[Desk task](https://opengoat.com/pnp/lemmas/c093ba49629b) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/c093ba49629b.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.S9a3cb1e91a7725e8fd6eb653907bfcc2`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## Exact equivalence

Fix a read at time $i$ and an earlier store at $j$. Under the renaming hypotheses,

$$
b(j)=b(i) \quad\Longleftrightarrow\quad j\text{ is the last store to }a(i)\text{ strictly before }i.
$$

The read gives a witness $u$ with $b(i)=u$. The store rule gives $b(j)=j$. If the renamed slots coincide then $j=u$ and the witness supplies every conjunct. Conversely, if $j$ is also a last writer, $j>u$ would contradict the absence of a later matching store after $u$, and $j<u$ would contradict the same property for $j$. Antisymmetry gives equality.

Other old addresses may be written between the writer and the read. No injectivity of the old address map or separate exclusivity assumption on reads and stores is used. This is the writer-identification step of the scratch-slot renaming argument.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/c093ba49629b.json) identifies the verified proof by verdict `906d3fecb7ff55437a18ffaf3984428228433ec391bb097d5d9e109ceab4ee34`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `b24f3cf786f2a7428c5284421fda0e900ed5f48c419f1a002ff1a556f13d8d1b`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
