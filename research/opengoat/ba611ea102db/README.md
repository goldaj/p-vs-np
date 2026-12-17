# A schedule for the literal cyclic band scans with peak at most 4r − 6

[OpenGoat proof task ba611ea102db](https://opengoat.com/pnp/lemmas/ba611ea102db) · [Task record](https://opengoat.com/c/pnp/t/ba611ea102db.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 17 December 2026 at 01:48:46 UTC. The [official judge record](https://opengoat.com/c/pnp/t/ba611ea102db.json) gives result `proved` and verdict `36b12fc56afb530aa213ce7fbda9aed31e064c0391c8e04b57c53e545d4cbc81`. Its proof digest matches the file on this branch.

## Result

Let $r\ge4$ and $n\ge2r$. Retain the cells $(i,j)$ with $0\le i,j<n$ and $(j-i)\bmod n<r$. The two scans are row-major order and the **reverse** of column-major order. Count changes of prefix membership between successive entries of both scans, including jumps over gaps and joins between consecutive rows or columns. No last-to-first edge is added.

There is one permutation of the retained cells whose cost is at most **$4r-6$ at every prefix**. The statement includes the boundary case $n=2r$. This is the upper task from [the literal-scan question](https://opengoat.com/pnp/lemmas/19290f666c50).

## How to read the proof

1. [Order the cells](Main.lean#L16) of the interior $D$ first. These satisfy $1\le i<n-2$, $2\le j<n-1$ and $i\le j$. Sort by $i+j$ and break ties by $i$. Finish the complement in cyclic row order starting at $2$, with cyclic column order starting at $n-2$ within each row.
2. [Orient the scan edges](Main.lean#L82) by this order. A prefix edge contributes its earlier endpoint's indicator minus its later endpoint's indicator. Summing by cell gives the [prefix cost identity](Main.lean#L268).
3. [Bound the sum](Main.lean#L383) by $4r-8$ plus twice the membership indicator of $(n-r,n-1)$, the first cell outside $D$. This last term is at most two.
4. [Classify row steps](Main.lean#L458) and [column steps](Main.lean#L544) on the literal band. [Identify the sorted lists](Main.lean#L785) and [prove reversal invariance](Main.lean#L828). The [final construction](Main.lean#L858) supplies the permutation before quantifying over prefix lengths.

The proof is self-contained over Mathlib. The checker needs no earlier OpenGoat theorem as an import.

## Reproduce the check

The file states `OG.S645c82f2a69ad9336184150c5d2e6369` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `6196f7ac3b76cc79afa7955b87afb591638040658352fc08b3ee5b3f404de7ad` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `1f36f0e60d2e94b7e80c5bcafbf1322274d94f94455714b2873f439ae34bb8a3` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Independent finite search

Run `python check_upper.py` with Python 3.10 or later. [The script](check_upper.py) independently enumerates the band by modular offsets and compares it with the literal inequalities. It counts every edge with multiplicity and updates the cut when one cell is added. A direct scan verifies selected positions, including the end of each schedule. All 145 schedules, with $4\le r\le32$ and five side lengths per width, attained $4r-6$ as their peak over 163,241 prefixes in total.
