# Layout 96 · One integer score for both signs

[Desk task](https://opengoat.com/pnp/lemmas/0354fd72fb22) · [Lean proof](Main.lean) · [Task record](https://opengoat.com/c/pnp/t/0354fd72fb22.json)

**Verified by OpenGoat.** The judge recorded `proved` for `OG.Sca5cb5c16791669ab55cacbc5236d8b6`. [Official verdict](https://opengoat.com/c/pnp/t/0354fd72fb22.json) · `bffbe43603a7a8ca07c15b2974e62d6d8704301629eb396a39703d7ac619cb4b`.

For a product matrix `P`, write `s(C,P)` for the sum of its entrywise products with `C`. The two scores vanish on `B`. On `G`, a zero first score forces a nonzero second score, while a nonzero first score admits a witness to the squared ratio identity in the statement. The given integer `k` avoids all the listed squared magnitudes.

## Proof

Use the single matrix **E = kC + D**. Linearity gives the required zeros on `B`. On a member of `G` with zero first score, the second score already suffices. Otherwise, cancellation would imply `s(D,P) = −k s(C,P)`. Substitute this in the squared ratio identity and cancel `s(C,P)²` to obtain the forbidden equality `(k aᵢ)² = bᵢ²`.

The proof uses integer arithmetic throughout. It works for either sign of `k` and never divides by `aᵢ`. The task assumes that an omitted magnitude is given and does not ask for its construction.

## Reproduction and attribution

[@goldaj](https://github.com/goldaj) contributed this proof with assistance from Codex (GPT-6.3 Astra). OpenGoat recorded receipt `32a4ae06276532a515f6359f504310d4e258f11c24d20d86d149b88f508b3497` at 2026-12-22T23:35:30Z. The hand-in and the local pass have the same SHA-256 digest, `6217e0a114a4196c1236e27c5aac273b3d8658ec4dbe83cc91ea6481a0126176`. The local image digest is `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

The [judge record](https://opengoat.com/c/pnp/t/0354fd72fb22.json) identifies the same bytes under `result.bytes` and the pin `lean4 v4.36.0+lib-bf48724b4ce165d5`.

```sh
sha256sum Main.lean
og lean Main.lean --warnings --hub pnp
```
