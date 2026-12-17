# Exact cyclic width-four pin cover at length 26

The minimum number of distinct width-four pins in a cyclically invariant cover of the nonzero 26-bit words is **65**. Here a pin fixes four distinct coordinates, with at least one pinned to 1; a cover is a union of rotation orbits.

The previously proved paired-coordinate construction at even length 26 has size 65. For the lower bound, a stabilizer of a four-element support has order dividing both four and 26; an assignment cannot enlarge that stabilizer. Every orbit therefore has length 13 or 26. A cover smaller than 65 would have size at most 52. Some pin must cover a weight-one word; its positive mask is a singleton, so the cover must contain a full orbit of length 26. Some pin must cover the all-one word, so the same cover must also contain an all-positive orbit. With the remaining budget at most 26, the other orbits consist of at most two short orbits, or one full orbit, subject to the all-positive constraint.

`find.mjs` enumerates 8,634 legal orbit representatives using canonical rotation of the support and pattern together, then 1,529,500 budget-feasible combinations with the two mandatory types. It screens against 2,275 actual nonzero necklace probes. The deterministic probe set is incomplete, but it can only remove a combination by exhibiting an actual uncovered word. The 26 remaining cases go to `verify.cpp`, which expands their explicit orbits and scans the complete nonzero word domain until the first miss for each. All 26 fail; the largest first missing integer word is 9,586,981. This is exhaustive at budget 52, not a random lower-bound estimate.

```sh
node find.mjs
g++ -O3 -std=c++17 verify.cpp -o verify
./verify
```

Source SHA-256: `bfdfb524ca0047385de7fb4fe660df0d50eed7e0a2d957a403e0120f87ecaf8e` (JS), `5143749dab79db77873e6ca916326408391b980312910ad1b4a26c25bfa13a93` (C++). The finite lower bound was replayed in both stages. This is not a Lean theorem, an OpenGoat submission, or a lower bound for all even lengths.
