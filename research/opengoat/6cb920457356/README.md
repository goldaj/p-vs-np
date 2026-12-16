# Six disjoint parent edges on eighteen vertices

[OpenGoat survey 6cb920457356](https://opengoat.com/pnp/lemmas/6cb920457356) · [Task record](https://opengoat.com/c/pnp/t/6cb920457356.json) · [Fifteen-bit question](https://opengoat.com/pnp/lemmas/4ee2d8353c8a)

**Six vertices per colour suffice to supply six disjoint bases.** Five additional tips per colour realize any binary word of length fifteen. The resulting size is eleven per colour. The minimality check below concerns the stronger requirement that all six bases have already been used before any bits are exposed.

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [survey finding `87561d8ca628`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/6cb920457356.json) records adoption of this finding on 16 December 2026 at 15:40:54 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

## Reading the construction

The seeds are A0, A1 and B0 with labels 1, 0 and 0, in that order. Each later vertex, called the tip, takes the negative sum of its two parents' labels. Each step adds the three edges of its triangle. A base is the edge joining the parents.

The six selected bases have twelve different endpoints. To append a tip with a chosen bit, use the corresponding pair.

| New tip colour | Bit 0 | Bit 1 |
|---|---|---|
| A | B1 C1 | B5 C4 |
| B | A0 C3 | A1 C0 |
| C | A3 B4 | A4 B0 |

## Complete construction and triangle audit

Rows are in insertion order, with consecutive tips on a common base grouped together. The last two columns list the neighbours of the tip colour that each parent already has just before the first use of that base.

| Tips | First parent | Second parent | Label | First parent's neighbours | Second parent's neighbours |
|---|---|---|---:|---|---|
| C0, C1, C2 | A0 | B0 | −1 | ∅ | ∅ |
| B1, B2, B3 | A1 | C0 | 1 | ∅ | B0 |
| A2, A3 | B1 | C1 | 0 | A1 | A0 |
| C3 | A2 | B2 | −1 | C1 | C0 |
| B4 | A0 | C3 | 0 | B0 | B2 |
| C4 | A3 | B4 | 0 | C1 | C3 |
| A4 | B2 | C4 | −1 | A1, A2 | A3 |
| C5 | A4 | B0 | 1 | C4 | C0, C1, C2 |
| B5 | A1 | C5 | −1 | B1, B2, B3 | B0 |
| A5 | B5 | C4 | 1 | A1 | A3, A4 |

At first use the parents are nonadjacent and have disjoint third-colour neighbour sets. Adding the base cannot close an older triangle. Reusing an existing base changes no older edge. Each tip has exactly its two parents as earlier neighbours when inserted, and every repeated edge is a base at every occurrence. The core has 40 edges and exactly 15 triangles.

After the core, append five tips of each colour using only the selected bases. They are independent since every parent is in the core. Disjointness of the six bases ensures that every earlier vertex meets exposed vertices of at most one colour. Each new tip contributes exactly one triangle, giving 30 triangles in total.

## Lower bound for already-used bases

With four or fewer vertices per colour, fewer than twelve vertices can be base endpoints because the last vertex is never a parent. For five per colour, [minimum.py](minimum.py) exhausts all chronological choices under the charged-prefix rules.

1. Move the three uncharged seeds first, preserving the order of every parent before its tip. Keep only the edges of prescribed triangles. Unused edges can be removed without harming the six chosen bases.
2. Choose any unordered pair of earlier vertices of different colours. The missing colour determines the new tip. An existing edge must be a base. A missing edge must have no common neighbour. These conditions are necessary by the shared-edge and unique-tip rules, and sufficient by the insertion argument above.
3. Enforce the balanced size bound. If a colour needs more missing bit types than it has tips left, no extension can succeed. Each new tip supplies at most one new type.
4. At size fifteen, for every surviving sequence, enumerate the Cartesian product of the six lists of bases and test for twelve distinct endpoints.

The search visited 334,343 nodes and pruned 297,779 for missing types. Exactly 418 full sequences supplied all six types. None admitted the required disjoint selection. The minimum core size for these six previously used bases is therefore six per colour. This leaves room for other methods of exposing fifteen bits.

## Reproduction

From this directory, the Python checks require only the standard library.

```sh
python six_bases.py
python minimum.py
```

[The graph verifier](six_bases.py) constructs the final graph, enumerates all rainbow triangles and checks every tip edge. It repeats these checks and verifies the labels and separation for all 32,768 binary extensions.

[Core.lean](Core.lean) checks the finite 18-vertex certificate with the Lean kernel using `decide`. Its four theorems check labels and balance, the entire triangle set, uniqueness of the tip edges, and the six outputs with distinct endpoints. The minimality search and the universal argument for appending new tips are separate. The standalone check passed without warnings in the pinned judge image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

```sh
og lean Core.lean --hub pnp --warnings
```
