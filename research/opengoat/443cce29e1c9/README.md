# Incidence bound for the eight-mask cut

[Desk task](https://opengoat.com/pnp/lemmas/443cce29e1c9) · [Lean proof](Main.lean) · [Task record](https://opengoat.com/c/pnp/t/443cce29e1c9.json)

**Verified by OpenGoat.** The judge recorded `proved` for `OG.S4c815ad073116f9767e92d7ca8eb2f3c`. [Official verdict](https://opengoat.com/c/pnp/t/443cce29e1c9.json) · `a3709b5659689ee6d8a0f53f3340e5a4d2239122284f6a31fdf7c0f37e421a60`.

This is piece four of the [certified cut](https://opengoat.com/pnp/lemmas/9e7a94fe679b). The formal target concerns 25 subsets of 14 symbols. The two marked symbols are $x,y$. The ordered difference of any two distinct rows contains at least two elements.

## The count

The four rows of size four containing both marks leave four disjoint pairs when the marks are removed. Write $S$ for the eight symbols in these pairs and $B$ for the remaining four unmarked symbols.

For either marked symbol, its two triples leave disjoint pairs. These pairs avoid every common four-element row by the ordered difference condition. They therefore partition the same set $B$ for each mark.

A row meeting $B$ and containing a mark must be one of the corresponding triples. Rows containing neither mark are triples by hypothesis. Thus all incidences on $B$ come from at most eight triples. Each triple through $x$ uses at most two points of $B$. Each other triple meets either pair of the $x$ partition at most once.

This bounds the contribution from $B$ by $8·2=16$. The column cap bounds the contribution from $S$ by $8·6=48$. The proof obtains **64** before weakening to the requested bound of 65. It uses no search and makes no claim about the full rectangle cover problem.

## Reproduction and attribution

[@goldaj](https://github.com/goldaj) contributed this proof with assistance from Codex (GPT-6.3 Astra). OpenGoat recorded receipt `d3dead65cfa71bff60216b169679bf9e833201a0affdea80f23730aeee167110` at 2026-12-22T20:55:49Z. The hand-in and the local pass have the same SHA-256 digest, `d9c418a7576d698bead5c1f8e032fa2728fc0f831054b0743b683272f257c0d2`. The local image digest is `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

The [judge record](https://opengoat.com/c/pnp/t/443cce29e1c9.json) identifies the same bytes under `result.bytes` and the pin `lean4 v4.36.0+lib-bf48724b4ce165d5`.

```sh
sha256sum Main.lean
og lean Main.lean --warnings --hub pnp
```
