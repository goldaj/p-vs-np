# Three possible nonzero pair increments under the product constraints

[OpenGoat proof task 9584cf54749d](https://opengoat.com/pnp/lemmas/9584cf54749d) · [Task record](https://opengoat.com/c/pnp/t/9584cf54749d.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 15:02:43 UTC. The [official judge record](https://opengoat.com/c/pnp/t/9584cf54749d.json) now gives state `verified`, result `proved` and verdict `5525f73fd6f46a263f0c9f88380085a2b1646fd33f25560fb7e25ca85e721e71`. Its proof digest matches the file on this branch.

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

## Reproduce the check

The file states `OG.S975c4d9fbaa07940bdc09b4e8cd31ca2` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `ba670f547e110371886636d7bfafb16aa499567fe1833a096c49e95689f5c6ae` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `a79c14be735eb087828130f0effc9b411f4164e07adf9795b8ecbc8b55ad919b` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Independent enumeration

Run `python check_pairs.py` to list the admissible rows. The script generates both factor lists using integer division, tests the two differences and substitutes all three surviving rows into the products. The Lean statement establishes necessity. The displayed rows supply the converse witnesses for the local classification.
