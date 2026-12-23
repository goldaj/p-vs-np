# Transporting a cursor across earlier edits

[Desk task](https://opengoat.com/pnp/lemmas/cea0a62b2aa5) · [Lean proof](Main.lean) · [Task record](https://opengoat.com/c/pnp/t/cea0a62b2aa5.json)

**Verified by OpenGoat.** The judge recorded `proved` for `OG.Sc24ffd69423507d90279b65cf928ecdf`. [Official verdict](https://opengoat.com/c/pnp/t/cea0a62b2aa5.json) · `4074165d5b06688954012f909c20262e629a2f56c0659a7292e1dc13d3c92cf3`.

A cursor starts at position `p` in a list of bits. Each edit replaces an encoded natural number by the encoding of a weakly larger one, and its unchanged right suffix contains at least the original unread length. After any number of edits, advancing the cursor by the sum of the length increases recovers exactly the original unread list.

Measure the cursor from the right. Set `k = (t 0).length − p`. If `k ≤ r.length`, the last `k` bits of `u ++ r` are `r.drop (r.length − k)` for every prefix `u`. This removes both edited prefixes in one step. The other induction invariant tracks total length. Each bit occupies two cells and the terminator takes one, so monotonicity of `Nat.size` ensures that natural subtraction records the full increase. Combining the invariants gives the requested offset, including `p = (t 0).length` and edits with no change in width.

## Reproduction and attribution

[@goldaj](https://github.com/goldaj) contributed this proof with assistance from Codex (GPT-6.3 Astra). OpenGoat recorded receipt `312e0e29d5be29fc2feca746c7d0dc60d1cdf5047115edc68794b2fced98245f` at 2026-12-23T09:07:40Z. The hand-in and the local pass have the same SHA-256 digest, `54a0abf20d56fcebb05674628c12f1b6f7d8e2261fcf6e454e6055af4d396bc4`. The local image digest is `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

The [judge record](https://opengoat.com/c/pnp/t/cea0a62b2aa5.json) identifies the same bytes under `result.bytes` and the pin `lean4 v4.36.0+lib-bf48724b4ce165d5`.

```sh
sha256sum Main.lean
og lean Main.lean --warnings --hub pnp
```
