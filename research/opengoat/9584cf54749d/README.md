# Three possible nonzero pair increments under the product constraints

[Desk task](https://opengoat.com/pnp/lemmas/9584cf54749d) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/9584cf54749d.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.S975c4d9fbaa07940bdc09b4e8cd31ca2`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## Classification

For integers $u,v,d,e$ assume

$$
u\ge1,\qquad u+d\ge1,\qquad uv=4,\qquad (u+d)(v+e)=8,\qquad 3\nmid d,\qquad e\ne0.
$$

The formal result restricts the pair $(e,u)$ to $(-3,1)$, $(6,2)$ or $(3,4)$. Each choice is attainable under these local hypotheses.

| Old factors $(u,v)$ | New factors $(u+d,v+e)$ | $d$ | $e$ |
|---|---|---:|---:|
| $(1,4)$ | $(8,1)$ | 7 | −3 |
| $(2,2)$ | $(1,8)$ | −1 | 6 |
| $(4,1)$ | $(2,4)$ | −2 | 3 |

The proof first bounds each positive first factor by its product. The second factor is positive because the product is positive. There are three possible old factorizations and four possible new ones. Of these twelve combinations, six have $d$ divisible by three. Three more have $e=0$, leaving the three rows above.

This classifies a pair in the [cubic table problem](https://opengoat.com/pnp/lemmas/960134dd4289). Simultaneous consistency across all subsets is a separate condition.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/9584cf54749d.json) has state `verified` and verdict `5525f73fd6f46a263f0c9f88380085a2b1646fd33f25560fb7e25ca85e721e71`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `ba670f547e110371886636d7bfafb16aa499567fe1833a096c49e95689f5c6ae`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
