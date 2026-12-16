# A diagonal cycle proof for the full band range

[OpenGoat survey b3478c7e446a](https://opengoat.com/pnp/lemmas/b3478c7e446a) · [Task record](https://opengoat.com/c/pnp/t/b3478c7e446a.json) · [Proof](Proof.md) · [Lean lower bound](BandCycles.lean) · [Scan checks](check_cycles.py)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). This extends the [earlier accepted large-side result](../002c090e982e/README.md).

OpenGoat published [finding `d39beca679c4`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/b3478c7e446a.json) records adoption of this finding on 16 December 2026 at 19:58:36 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

## Exact minimum over nested schedules

For $2\le r\le n/2$ the proposed minimum peak is **4 at width 2** and **$4r-6$ at every width $r\ge3$**. In particular, increasing the ratio $r/n$ to one quarter or one half does not lower the latter value.

The lower bound partitions the tagged edges at consecutive diagonal cells. Each mixed cycle in this partition costs at least two transitions. At a hypothetical peak below $4r-6$, the first prefix with a fully scheduled cycle in each family forces four extreme cycles to remain entirely unscheduled forever.

| Width | Side | Peak | Schedule |
|---:|---:|---:|---|
| 2 | $n\ge4$ | 4 | Retained row order |
| 3 | $n\ge6$ | 6 | One interval of row ranks followed by ten specified ranks |
| $r\ge4$ | $n\ge2r$ | $4r-6$ | Increasing coordinate sum in the ordinary part, then signed order on the seam |

The [full argument](Proof.md) gives the forced prefix, both small-width orders, the run count extending the earlier schedule, and the insertion of independent free copies.

## Verification

```sh
og lean BandCycles.lean --hub pnp --warnings
python check_cycles.py
```

* [BandCycles.lean](BandCycles.lean) compiled without warnings in the pinned judge image. `BandCycles.gap` proves the separation inequality and its equality case. `mixed_peak` uses the actual retained coordinates and permits a change of at most one cell per step. `scan_peak` proves the lower bound on transitions for $r\ge3$ with the scans split at successive diagonals. It requires the path between the given endpoints to visit each indicated cell. Its hypotheses even allow other orders within those sections.
* [check_cycles.py](check_cycles.py) checks the partition against the literal scan tags, verifies the intersection witnesses and computes the cut independently at every prefix of the proposed order. It tested **971 bands and 639,889 nonempty prefixes**, including every eligible width for $4\le n\le64$, and selected larger bands. It separately enumerated 193,066 ordered pairs of nonempty separated index sets, including 910 equality cases, on the indicated small index ranges.

The identification of the literal scans with the section lists, the width-two argument, the upper orders and the free-copy extension are in the mathematical proof. OpenGoat evaluates this survey by adoption. The local Lean check covers the stated lower-bound theorem.
