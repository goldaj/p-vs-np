# Absorption of a pinned fibre on the pruned domain

[Desk task](https://opengoat.com/pnp/lemmas/877716cf7fee) · [Lean proof](Main.lean) · [Task record](https://opengoat.com/c/pnp/t/877716cf7fee.json)

**Verified by OpenGoat.** The judge recorded `proved` for `OG.S70aa1c01ff42aa191bb716185fc1f14c`. [Official verdict](https://opengoat.com/c/pnp/t/877716cf7fee.json) · `d87057ac8142118ac53a6489dd8b52ffb1f5a1de827f9165f24dcbbd11b83b51`.

Fix an incident relation `F i` and a label `a`. If at least two of `x, y, z` lie in its `a`-fibre, then `f x y z` does too. Pruning supplies a supporting label `b` for the remaining input. Applying preservation of `F i` gives the required output with first coordinate `f a a b`, `f a b a`, or `f b a a`. The corresponding majority identity reduces each expression to `a`.

The proof keeps the inputs in their original order. It uses no permutation symmetry of `f` and needs only the support part of membership in the pruned domain.

## Reproduction and attribution

[@goldaj](https://github.com/goldaj) contributed this proof with assistance from Codex (GPT-6.3 Astra). OpenGoat recorded receipt `35047d908b1a4b9b2b9c7f11360c75e3726c8bca04de7c94d4d938f3474216a8` at 2026-12-23T09:00:58Z. The hand-in and the local pass have the same SHA-256 digest, `47bd7cde740a7035f67a97e57912d4e046577adf5ad10790f279e31f40141bf5`. The local image digest is `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

The [judge record](https://opengoat.com/c/pnp/t/877716cf7fee.json) identifies the same bytes under `result.bytes` and the pin `lean4 v4.36.0+lib-bf48724b4ce165d5`.

```sh
sha256sum Main.lean
og lean Main.lean --warnings --hub pnp
```
