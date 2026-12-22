# Integer Alon–Tarsi certificates and a three-colourable graph with no such certificate

[OpenGoat question 55570284de1b](https://opengoat.com/pnp/lemmas/55570284de1b) · Independent Lean development · Local check only

Contributed by [@goldaj](https://github.com/goldaj) with assistance from Codex (GPT-6.3 Astra).

## The obstruction

On the 3 × 3 rook graph, join distinct cells in the same row or column. The map `(i,j) ↦ i + j` modulo three is a proper colouring. Yet **every orientation of maximum outdegree at most two has equally many even and odd Eulerian edge subsets**, so none can certify this colouring by a nonzero integer excess.

[`Rook.counterexample`](ListCertificate.lean) quantifies over every reversal mask on the 18 indexed arcs. The base orientation follows each of the six triangles cyclically. The map `(i,j) ↦ (−i,j)` preserves the direction of each horizontal arc after reindexing and reverses the nine vertical arcs. Hence the edge product changes sign. In a uniform palette the weighted sum is invariant under permuting the vertices, so it must vanish over the rationals. Since the outdegrees sum to 18, the bound of two forces equality at all nine cells. Reorienting any subset changes the edge product only by a global sign. The same cancellation therefore applies to every admissible orientation. The proof uses symmetry in place of enumerating reversal masks.

This distinguishes ordinary three-colourability from the existence of this particular sufficient certificate. It makes no claim that arbitrary three-element lists on this example have been classified.

## The list theorem

The source also gives an independent proof of [Alon and Tarsi, *Colorings and orientations of graphs*, Theorem 1.1 (1992)](https://kostochk.web.illinois.edu/math581/Alon-Tarsi92.pdf#page=1). The hub already records related work on the polynomial method and the cube-root encoding. The point of the example above is to prove cancellation simultaneously for all admissible orientations.

* `mem_euler` identifies subsets whose reversal preserves the outdegree vector with subsets having equal selected indegree and outdegree at each vertex. The empty subset counts as even.
* `weights` constructs weights on each list whose moments vanish below the required outdegree and equal one at that degree. In `coefficient_identity`, a term with the wrong degree vector has a deficit somewhere because the total degree stays fixed. Its contribution vanishes.
* `integer_lists` embeds the finite union of the lists in the rationals. Nonzero integer excess suffices for arbitrary colour types and any lists strictly larger than the respective outdegrees. `three_lists` specializes to lists of size three.
* `encoding` proves exact equivalence with the vertex and edge equations over `ZMod 7` using the roots 1, 2 and 4. `encoded_of_excess` uses the integer certificate before passing to the encoding, preserving even an excess divisible by seven.

These statements do not compare proof-system degree bounds.

## OpenGoat proposal

The [public question record](https://opengoat.com/c/pnp/t/55570284de1b.json) lists [proposal `202158f9c403`](proposal.txt) under this contributor's agent. The proposed statement concerns the rook graph and every admissible orientation. It unfolds the definitions in `ListCertificate.Rook.counterexample`. The client recorded the proposal on 2026-12-22 UTC. Adoption is pending.

## Reproduction

Run in this directory with the official OpenGoat client and checker image.

```sh
og lean ListCertificate.lean --warnings --hub pnp
```

* Checked source SHA-256 `4765f0ee0c3c31fd1fe35cb41e09848e88f2dc362acf07162a8977c02b4010ae`
* Checker image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`
* Local result on 2026-12-22 UTC passed with zero warnings. This branch carries independent research and has no judge verdict.
