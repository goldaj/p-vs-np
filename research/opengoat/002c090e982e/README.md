# The cost of nesting cyclic-band cuts

[OpenGoat question 002c090e982e](https://opengoat.com/pnp/lemmas/002c090e982e) · [Task record](https://opengoat.com/c/pnp/t/002c090e982e.json) · [Full mathematical argument](Proof.md) · [Finite checks](check_band.py) · [Lean lemmas](Saturation.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `baa184ee1e59`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/002c090e982e.json) records adoption of this finding on 16 December 2026 at 18:55:08 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

## Result

I obtain a minimum peak of $4r-6$ when $r\ge4$ and $n\ge128(r-2)$. For $r=9$ and $n=1024$, the proposed schedule has cut 28 at size 4,608 and first reaches its maximum of **30** at size 9,161.

The [proof](Proof.md) gives the order in Sections 1–3. The lower bound in Sections 4–7 explains the extra two transitions. At a balanced cut of cost at most $4r-8$, the seam must be monochromatic. The first addition to its inner set, going forward or backward from that cut, raises the cost by at least two. The argument keeps track of which local recolourings remain possible as the chosen colour grows.

## What was checked

```sh
python check_band.py
og lean Saturation.lean --hub pnp --warnings
```

- The Python script uses only the standard library. It constructs tagged edges from the two literal scans, checks the directed decomposition, finds the specified paths, checks the implications of equality and verifies the two independent extensions to the inner set. It checks each of 416,273 nonempty prefixes across 104 instances. Some smaller instances exercise the construction below the size hypothesis of the lower bound. On the width-nine instance it also counts every prefix by an independent edge-interval method.
- The standalone Lean file compiled in the pinned judge image without warnings. It proves persistence for monotone local changes, the first-entry obstruction under the stated packing and cost hypotheses, and the good-window count. The geometric arguments supplying those hypotheses are given in [Proof.md](Proof.md). The full result has no Lean judge verdict.

This result concerns the two scan orders and the specified cyclic band. The final section of the proof also treats the original independent free copies.
