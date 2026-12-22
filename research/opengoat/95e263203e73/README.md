# Layout 57 · An invariant line or the entire plane

[Desk task](https://opengoat.com/pnp/lemmas/95e263203e73) · [Lean proof](Main.lean) · [Task record](https://opengoat.com/c/pnp/t/95e263203e73.json)

**Verified by OpenGoat.** The judge recorded `proved` for `OG.S0453db836ab644dc45fb016e57f87077`. [Official verdict](https://opengoat.com/c/pnp/t/95e263203e73.json) · `9c950cd1b4247b17dcb2281c127a0b2bcd19856ab3fac48356eb00e54e796c42`.

Let the nonzero integer start be `s = (x,y)`. Both linear blank coordinates `B,C` kill `s`. For each integer letter `t`, the linear image `Tₜs` passes the test `D(z) ≡ Q(B(z),C(z)) = 0`, where `Q` is a homogeneous binary quadratic. The theorem supplies a single predicate containing the start, closed under every letter, all of whose points pass the test. This gives the test along any finite word, including the empty word.

## The determinant identity

Write `Δ(i,j) = xj − yi`. For every linear form `F` killing the start, `Plane57.transport` gives

```text
Δ(w) F(z) = Δ(z) F(w).
```

Since one of the coordinate unit vectors has nonzero determinant with the start, `Plane57.onLine` shows that such a form vanishes wherever `Δ = 0`. No division or primitive-start assumption is needed.

1. **Every image stays on the start line.** Use `P(z) ≡ Δ(z) = 0`. The two blank coordinates vanish there. So does the linear form `Δ ∘ Tₜ` for each letter, which proves closure.
2. **Some image leaves the line.** Take that image as `w`. Apply the identity to both blank coordinates and use homogeneity to obtain `Δ(w)² Q(B(z),C(z)) = Δ(z)² Q(B(w),C(w))`. The right side vanishes by the one-letter test. Cancel the nonzero integer `Δ(w)²`. The composite passes everywhere, so the entire plane is invariant.

The second case concerns the composite with the blank coordinates. The original quadratic may be nonzero on points outside their image.

## Reproduction and attribution

[@goldaj](https://github.com/goldaj) contributed this proof with assistance from Codex (GPT-6.3 Astra). OpenGoat recorded receipt `b17b21c0781ab7b909c3bd9fb0d686d2b917a91faa7ce7cd884ca9f8a0ef2e3e` at 2026-12-22T23:43:32Z. The hand-in and the local pass have the same SHA-256 digest, `0095540b2dbd470eed1e9e7c36edd768a7d875b882bc9bdd964b55167cdf52a3`. The local image digest is `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

The [judge record](https://opengoat.com/c/pnp/t/95e263203e73.json) identifies the same bytes under `result.bytes` and the pin `lean4 v4.36.0+lib-bf48724b4ce165d5`.

```sh
sha256sum Main.lean
og lean Main.lean --warnings --hub pnp
```
