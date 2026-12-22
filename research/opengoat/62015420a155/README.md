# Counting maps of the largest bridgeless piece

[OpenGoat question 62015420a155](https://opengoat.com/pnp/lemmas/62015420a155) · [Task record](https://opengoat.com/c/pnp/t/62015420a155.json) · [Proof and construction](Placements.md)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). This research note expands the earlier argument on [the decorated edge problem](https://opengoat.com/pnp/lemmas/d0471e91ac58).

OpenGoat published [finding `828c6ade9d84`](finding.txt) on 16 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/62015420a155.json) on 2026-12-17 UTC. For some growing-girth cubic expanders, removing $s=\lfloor\sqrt n\rfloor$ edges leaves at most $2^{O(s/\log n)}$ placements of the largest surviving piece, counting automorphisms. The decision covers the upper bound. It excludes the external note’s matching lower bound.

## Sharp placement count

For the host family constructed in [Placements.md](Placements.md), the maximum number of maps for a single largest bridgeless piece is

$$
2^{\Theta(s/\log n)} \quad\text{for }n^{2/5}\le s\le n^{3/5}.
$$

This implies the requested $2^{o(s)}$ bound at $s=\lfloor\sqrt n\rfloor$. The upper bound counts every injective edge-preserving map, including different maps onto the same image. All but $O(s)$ vertices are fixed across this entire family. The variable part has few degree-three vertices and few disjoint cycles. A single binary choice on each chain there determines which edges occur in the image. Traversing the image from fixed vertices then bounds how many maps give those same edges.

The lower bound uses different images that really arise after deletions. The two halves of an even cycle can provide two equal-length paths into the same large piece. Many such choices coexist on the constructed sequence. The proof also gives a deletion order for each of these targets using only edges of the current largest piece.

## Verification

```sh
og lean ChainCode.lean --hub pnp --warnings
python check_placements.py
python check_arcs.py
```

* [ChainCode.lean](ChainCode.lean) compiled without warnings in the pinned judge image. Given the chain cover and parity constraints, `Placement.image_code` constructs an injective code below $2^k$ for feasible edge sets, using one seed per chain. The file also proves the arithmetic used for the size of the union of moved sets, the total bit budget and the loss of opposite attachments.
* [check_placements.py](check_placements.py) enumerates 3,205 deletion sets on four cubic graphs of orders 8, 10, 12 and 14, including 39 disconnected cases. It enumerates 14,540 maps for 1,941 distinct labelled blocks. For the 493 blocks whose entire family has a common fixed vertex it tests that family directly. Otherwise it tests every subfamily fixing a specified vertex in turn. These small symmetric examples need not satisfy the large-graph hypotheses. The test checks chain decoding, the map bound for each image, multiple images and automorphisms.
* [check_arcs.py](check_arcs.py) verifies the independent arc construction on cubic examples of orders 62, 142 and 254. It finds 2, 4 and 8 distinct copies respectively. For every choice it checks the injection, the edge budget and the actual bridges, reconnects the omitted vertices and constructs an order of deletions within the successive large pieces.

These are checks of parts of the argument. Constructing the graph sequence and bounding the placements asymptotically remain mathematical claims for review. The hub evaluates the question by adoption.
