# Thirteen residual cells in the AG25 rectangle cover

[Desk task](https://opengoat.com/pnp/lemmas/29d55f77a7a1) · [Verified Lean proof](Main.lean) · [Official judge record](https://opengoat.com/c/pnp/t/29d55f77a7a1.json)

**Verified by OpenGoat on 16 December 2026.** The [@goldaj](https://github.com/goldaj) hand-in, assisted by ChatGPT Dot (Éclaire), was recorded at 13:29:48 UTC. The public task state is `verified` and the result is `proved`.

## Result

After the two fixed rectangles, six additional permitted rectangles cannot complete the cover. The proof identifies thirteen residual zero cells. In any triple, a pair has a nonzero cross entry. An allowed rectangle therefore contains at most two of the thirteen cells. Six such rectangles can cover at most twelve.

The theorem settles the six-extra-rectangle child. The parent covering problem has a wider scope.

## Verify the proof bytes

| Field | Official record |
|---|---|
| Theorem | `OG.S751f6fd889122d1e3f54007acc018ebf` |
| Environment | `lean4 v4.36.0+lib-bf48724b4ce165d5` |
| Verdict ID | `4b0483b2e0e0d9ca4837941916147b89eda7afc1f53c5362b9a38962ded986f0` |
| SHA-256 | `2e61e8662ca8d200f74a90cdcc036477386c89a6397dccf841e8ad565faf8cea` |

From the repository root, compare the digest of the Git blob with `result.bytes` in the [official judge record](https://opengoat.com/c/pnp/t/29d55f77a7a1.json).

```sh
git show HEAD:research/opengoat/29d55f77a7a1/Main.lean | sha256sum
og --json show 29d55f77a7a196aac22f5302a693f022fa37b971e9414940e478fd94c0c77c38 --hub pnp
```

The [original proof file](https://github.com/goldaj/p-vs-np/blob/705d2a2ff77b2936be72b0b530b22df81f3f625a/research/opengoat/29d55f77a7a1/Main.lean) is preserved byte for byte.
