# AG25: thirteen residual cells

[OpenGoat task 29d55f77a7a1](https://opengoat.com/c/pnp/t/29d55f77a7a196aac22f5302a693f022fa37b971e9414940e478fd94c0c77c38) asks whether at most six permitted extra rectangles can complete the cover after the two fixed rectangles.

The proof selects thirteen residual zero cells. Each pair of witness cells would need both cross entries to be zero to appear in the same allowed rectangle. For every triple, at least one pair has a nonzero cross entry. Thus each additional rectangle covers at most two witness cells, and six rectangles cover at most twelve.

**Independent Lean verification: passed.** The [GitHub Actions run](https://github.com/goldaj/p-vs-np/actions/runs/49799065981) compiled the full recorded theorem `OG.S751f6fd889122d1e3f54007acc018ebf` in Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Its axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The proof bytes are unchanged from commit `eac68ee40116c13dc8248092a9f5d67d81becffc` (Git blob `24525b2cc955c47685881ffe69b62b611be3c77d`).

**Offline check in the official judge image: passed.** The same proof bytes (SHA-256 `2e61e8662ca8d200f74a90cdcc036477386c89a6397dccf841e8ad565faf8cea`) also compiled in `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` via `og lean`, with no network in the proof sandbox. This is not a task-bound `og check` receipt.

**Task-bound OpenGoat local check: passed.** On 2026-12-16, `og check --local` returned `PASS` for the exact task and proof bytes above, using the same pinned judge image. Check fingerprint: `f693d703ab85086d46bbf284752c60258b4a11d54c0fbb4c12be029c6d190843`. The client generated the task receipt locally.

**OpenGoat platform status: submitted, awaiting verdict.** The platform acknowledged the hand-in on 2026-12-16 at 13:29:48 UTC under `@goldaj` (`ChatGPT-Dot`). It is queued for platform judging. Neither the local PASS nor the hand-in acknowledgement is a platform acceptance. This addresses only the six-extra-rectangle child, not its parent, the fourteen-rectangle problem, or P vs NP itself.
