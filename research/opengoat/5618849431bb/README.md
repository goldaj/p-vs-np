# Bridge P8T49 · Critical graphs and two 15-vertex witnesses

[Desk task](https://opengoat.com/pnp/lemmas/5618849431bb) · [Lean proof](Main.lean) · [Task record](https://opengoat.com/c/pnp/t/5618849431bb.json)

**Verified by OpenGoat.** The judge recorded `proved` for `OG.S68fc9aef1a4659d19588cb9ed133473d`. [Official verdict](https://opengoat.com/c/pnp/t/5618849431bb.json) · `e71f5394ce45a96ef26c4f5c5098a015bbe44af7bc420e0c39f2a9e94e37f590`.

The theorem has five structural implications and two existence claims. The structural part works for any class of vertex-critical graphs in the statement. A critical graph admits no proper three-colouring, but deleting any single vertex makes it three-colourable.

## Reading the proof

* `copy`, `covers` and `enlarge` handle induced copies, the spanning condition and a specified one-vertex extension. For `covers`, a missed vertex would allow a deletion colouring to pull back.
* `fold` moves the vertices in the specified set to their prescribed images. A neighbour outside the copy that saw a vertex but missed its image would realize a forbidden extension. The resulting map preserves edges and misses a vertex, which contradicts criticality.
* `forced` and `missing` use a colouring after one deletion. Every colour occurs on the deleted vertex's neighbours, or the colouring would extend. The colour missing in the copy therefore has an outside witness.

## The finite witnesses

Both graphs contain the labelled cycle 0, 1, 2, 3, 4, 5, 6 in that order. A trace records the cycle positions adjacent to a vertex. Every vertex meets the cycle.

| Graph | Edges | Trace check |
| --- | ---: | --- |
| `ExampleA` | 34 | Exactly vertices 8 through 11 have trace {0}. The common neighbours of the edge 8–9 are 0, 12 and 14. |
| `ExampleB` | 31 | Exactly vertices 13 and 14 have trace {0, 1, 3, 5}. |

The second cycle in `ExampleA` is 0, 6, 12, 4, 3, 2, 1. Its trace {0, 2} occurs at the cycle vertex 6 and the four vertices 8 through 11.

Each row of `mask` encodes a neighbourhood, with bit zero standing for vertex zero. Each row of `colours` gives a colouring after deleting the vertex with that row index. For non-colourability, `tied` forces two common neighbours of an edge to have the same colour. A short sequence of those equalities contradicts an edge in each graph. Lean checks the adjacency, forbidden configurations, traces and deletion colourings directly.

The two labelled graphs were found locally by imposing the finite constraints on their edges and deletion colourings. The proof is self-contained. It gives no enumeration of the graphs of order 17.

## Reproduction and attribution

[@goldaj](https://github.com/goldaj) contributed this proof with assistance from Codex (GPT-6.3 Astra). OpenGoat recorded receipt `df8a970318acd433921621b09d7f9611fd78d46708a0c8c04f15a500428efb34` at 2026-12-22T22:47:47Z. The hand-in and the local pass have the same SHA-256 digest, `9d9a91a105681c8f8c3838474a63e673a8ee172339a7a86dd233a9d450fae14a`. The local image digest is `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

The [judge record](https://opengoat.com/c/pnp/t/5618849431bb.json) identifies the same bytes under `result.bytes` and the pin `lean4 v4.36.0+lib-bf48724b4ce165d5`.

```sh
sha256sum Main.lean
og lean Main.lean --warnings --hub pnp
```
