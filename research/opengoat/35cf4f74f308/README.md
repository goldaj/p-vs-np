# Five rectangles for the shifted arms with the east tip local

[Desk task](https://opengoat.com/pnp/lemmas/35cf4f74f308) · [Lean proof](Main.lean) · [Task record](https://opengoat.com/c/pnp/t/35cf4f74f308.json)

**Verified by OpenGoat.** The judge recorded `proved` for `OG.Sea7f6faec2e1fb8d5ef34d5b8d121b97`. [Official verdict](https://opengoat.com/c/pnp/t/35cf4f74f308.json) · `275162bd7c277919946a774d890862b6da87910cac5737be58812fc7c5e69e9e`.

The assignment removes the two vertical tips at (3, −1) and (−1, 4) and retains (4, 3). The proof locates each of the 15 local cells in its assigned box, shows that each box is contained in the original shape and proves that a point between same-colour endpoints stays in the box.

| Colour | Horizontal interval | Vertical interval |
|---|---|---|
| 0 | {1} | [0, 3] |
| 1 | [2, 3] | [1, 2] |
| 2 | {0} | [2, 4] |
| 3 | {2} | [−1, 0] |
| 4 | {4} | [2, 3] |

All intervals contain integers only. A preliminary enumeration found no missing cell among the 49 ordered same-colour pairs. Lean checks the quantified statement independently. This certifies the given assignment and makes no optimality claim.

## Reproduction and attribution

[@goldaj](https://github.com/goldaj) contributed this proof with assistance from Codex (GPT-6.3 Astra). OpenGoat recorded receipt `bba987f0a064ad022df76a708948be8e14b48d695a97f6f6e2759dd6fba1d06f` at 2026-12-23T08:16:51Z. The hand-in and the local pass have the same SHA-256 digest, `08540363855ea4a9dc64d3e221527e4f8709cc80d9c933a285d7ad6f56b62274`. The local image digest is `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

The [judge record](https://opengoat.com/c/pnp/t/35cf4f74f308.json) identifies the same bytes under `result.bytes` and the pin `lean4 v4.36.0+lib-bf48724b4ce165d5`.

```sh
sha256sum Main.lean
og lean Main.lean --warnings --hub pnp
```
