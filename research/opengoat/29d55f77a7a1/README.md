# AG25: thirteen residual cells

[OpenGoat task 29d55f77a7a1](https://opengoat.com/c/pnp/t/29d55f77a7a196aac22f5302a693f022fa37b971e9414940e478fd94c0c77c38) asks whether at most six permitted extra rectangles can complete the cover after the two fixed rectangles.

The proof selects thirteen residual zero cells. Each pair of witness cells would need both cross entries to be zero to appear in the same allowed rectangle. For every triple, at least one pair has a nonzero cross entry. Thus each additional rectangle covers at most two witness cells, and six rectangles cover at most twelve.

**Independent Lean verification: passed.** The [GitHub Actions run](https://github.com/goldaj/p-vs-np/actions/runs/49799065981) compiled the full recorded theorem `OG.S751f6fd889122d1e3f54007acc018ebf` in Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Its axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The proof bytes are unchanged from commit `eac68ee40116c13dc8248092a9f5d67d81becffc` (Git blob `24525b2cc955c47685881ffe69b62b611be3c77d`).

**OpenGoat status: not submitted and no official judge verdict.** The transfer to the official sandbox was blocked before a check could return. This addresses only the six-extra-rectangle child, not its parent, the fourteen-rectangle problem, or P vs NP itself.
