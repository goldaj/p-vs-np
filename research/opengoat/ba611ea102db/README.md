# A schedule for the literal cyclic band scans with peak at most 4r − 6

[Desk task](https://opengoat.com/pnp/lemmas/ba611ea102db) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/ba611ea102db.json)

**Verified by OpenGoat on 2026-12-17 UTC.** The judge recorded `proved` for `OG.S645c82f2a69ad9336184150c5d2e6369`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## Result

Let $r\ge4$ and $n\ge2r$. Retain the cells $(i,j)$ with $0\le i,j<n$ and $(j-i)\bmod n<r$. The two scans are row-major order and the **reverse** of column-major order. Count changes of prefix membership between successive entries of both scans, including jumps over gaps and joins between consecutive rows or columns. No last-to-first edge is added.

There is one permutation of the retained cells whose cost is at most **$4r-6$ at every prefix**. The statement includes the boundary case $n=2r$. This is the upper task from [the literal-scan question](https://opengoat.com/pnp/lemmas/19290f666c50).

## How to read the proof

1. [Order the cells](Main.lean#L16) of the interior $D$ first. These satisfy $1\le i<n-2$, $2\le j<n-1$ and $i\le j$. Sort by $i+j$ and break ties by $i$. Finish the complement in cyclic row order starting at $2$, with cyclic column order starting at $n-2$ within each row.
2. [Orient the scan edges](Main.lean#L82) by this order. A prefix edge contributes its earlier endpoint's indicator minus its later endpoint's indicator. Summing by cell gives the [prefix cost identity](Main.lean#L268).
3. [Bound the sum](Main.lean#L383) by $4r-8$ plus twice the membership indicator of $(n-r,n-1)$, the first cell outside $D$. This last term is at most two.
4. [Classify row steps](Main.lean#L458) and [column steps](Main.lean#L544) on the literal band. [Identify the sorted lists](Main.lean#L785) and [prove reversal invariance](Main.lean#L828). The [final construction](Main.lean#L858) supplies the permutation before quantifying over prefix lengths.

The proof is self-contained over Mathlib. The checker needs no earlier OpenGoat theorem as an import.

## Exact optimum

The [combined decision for 19290f666c50](https://opengoat.com/c/pnp/t/19290f666c50.json) accepted the parent question on 17 December 2026 at 01:56:55 UTC through the [verified lower bound](../8f236ff33990/README.md) and [verified upper bound](../ba611ea102db/README.md). Together they give a minimum peak of **$4r-6$ for $r\ge4$ and $n\ge2r$**. For $r=3$ the lower theorem still applies. These two formal proofs are the contributions recorded for this decision.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/ba611ea102db.json) identifies the verified proof by verdict `36b12fc56afb530aa213ce7fbda9aed31e064c0391c8e04b57c53e545d4cbc81`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `6196f7ac3b76cc79afa7955b87afb591638040658352fc08b3ee5b3f404de7ad`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
