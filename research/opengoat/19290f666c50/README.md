# Closed Lean proofs for both cyclic band bounds

[OpenGoat question 19290f666c50](https://opengoat.com/pnp/lemmas/19290f666c50) · [Task record](https://opengoat.com/c/pnp/t/19290f666c50.json) · [Standalone statements](Statements.lean) · [Both proofs](BandTheorems.lean) · [Direct checks](check_scans.py)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

OpenGoat published [finding `0edddbc50314`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/19290f666c50.json) accepted the parent question on 17 December 2026 at 01:56:55 UTC through two checked child tasks. The [lower proof](https://github.com/goldaj/p-vs-np/blob/5f355c68f1f312bdcb49ceb69e34039a25499567/research/opengoat/8f236ff33990/README.md) and [upper proof](https://github.com/goldaj/p-vs-np/blob/5f355c68f1f312bdcb49ceb69e34039a25499567/research/opengoat/ba611ea102db/README.md) each have an official judge verdict. The parent records no separate adoption of the earlier finding.

## Result

Both requested statements **and their complete proofs** compile locally in the pinned P vs NP Lean image. The only parameter conditions are the two inequalities shown in each row.

| Statement | Parameters | Quantifiers after choosing the board |
| --- | --- | --- |
| [Lower](BandTheorems.lean#L1560) | $2r\le n$, $3\le r$ | Every permutation has some $k$ at most its length with cut at least $4r-6$. |
| [Upper](BandTheorems.lean#L1273) | $2r\le n$, $4\le r$ | There is a single permutation whose cut is at most $4r-6$ for every natural $k$. |

Thus the minimum over orders of their maximum prefix cut is exactly **$4r-6$** for $r\ge4$, including $n=2r$. The formal result concerns the two retained scans. The [earlier reduction](https://github.com/goldaj/p-vs-np/blob/96e9613175860de6b818d6fc482669b931cc9f3c/research/opengoat/b3478c7e446a/Proof.md) explains how to fill the free copies on the full board.

## Copying the statements

Use the complete right-hand side of `ProposedLower` or `ProposedUpper` in [Statements.lean](Statements.lean). Each is a closed proposition. They share no definitions or instance declarations. The text of each proposition also occurs verbatim as the corresponding theorem type in [BandTheorems.lean](BandTheorems.lean). Both files import only Mathlib modules.

* Signed integer coordinates make $4r-6$ and the shifted inequalities ordinary integer arithmetic. From the hypotheses $n$ and $r$ are positive. The board is the product of two ranges of size $n$.
* For $0\le i,j<n$, the two conditions $j<i+r$ and $(i\le j\lor n+j<i+r)$ express $(j-i)\bmod n<r$. In the wrap case $j<i$, the first inequality is automatic. In the nonwrap case the second is automatic.
* `R` sorts all retained cells by row then column. `C` sorts all retained cells by column then row and reverses the **whole list**. Each comparator is a total lexicographic order. The initial `Finset.toList` order is immaterial.
* A schedule is a permutation of `R`. This enforces the domain and multiplicity of the cells. A single `take k` supplies the membership test on both lists. In the upper statement $k$ beyond the length selects the whole list and adds zero.
* Zipping a list with its tail includes its joins between consecutive rows or columns and every jump over an omitted interval. It omits a last-to-first edge. The two sums are added separately even if an unordered pair occurs in both. The cyclic condition belongs to the band.

## Proof map

The [upper calculation](../149d9efeb9b1/README.md) orders the interior by increasing coordinate sum with a row tie-break, then completes the seam. The proof uses the scan adjacency analysis for [rows](BandTheorems.lean#L873) and [columns](BandTheorems.lean#L959). The [sorting argument](BandTheorems.lean#L1200) equates the literal `mergeSort` expressions with these sorted lists. [Reversal](BandTheorems.lean#L1243) preserves the transition count by symmetry of each edge cost.

The [earlier lower bound](../b3478c7e446a/README.md) gave a [mixed-cycle theorem](BandTheorems.lean#L379). To connect it to the literal lists, assign to each retained cell the number of cuts already encountered in its row scan and separately in its column scan. [Prices](BandTheorems.lean#L1321) proves that a difference of these counts bounds the change of membership between the endpoints of any ordered subinterval.

Write $d_i=(i,i)$ and $t_i=(i,i+1)$. For each $0\le i<n-1$ consider the following two pieces.

* From $d_i$ to $t_i$ the column scan contains the entire column segment. The row scan supplies the return edge.
* From $t_i$ to $d_{i+1}$ the row scan contains the entire row segment. The column scan supplies the return edge.

A [mixed piece](BandTheorems.lean#L1387) has a cell of colour opposite to its starting cell. Passing through that cell and returning costs at least two transitions. [One level](BandTheorems.lean#L1439) checks the required order inequalities on all cells, including the wrap portions. [Summing](BandTheorems.lean#L1492) telescopes from one diagonal point to the next. The combined variation pays for every mixed piece. There is no assumption about previously partitioned lists or abstract segments.

Finally, taking one more entry in a permutation changes at most one membership bit. The mixed-cycle theorem applies to these actual prefixes with $m=n-1$ and $b=r-2$. Its size test $2b+3\le m$ is exactly $2r\le n$, and $4b+2=4r-6$.

## Reproduce

```sh
og lean Statements.lean --hub pnp --warnings
og lean BandTheorems.lean --hub pnp --warnings
python3 check_scans.py
```

Both local Lean checks passed without warnings using image `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. This question uses adoption. A separate proof task would need its own checker receipt and judge verdict.

| File | SHA-256 of locally compiled bytes |
| --- | --- |
| `Statements.lean` | `4edd7f02b5ff3362e5e5f779216c3d18203b78066b872646cf5613e6c09dfc79` |
| `BandTheorems.lean` | `89e8ae1c6a757fcbe348f14ede27cd39a072ad662559caff268fdfdf38278273` |

The independent script checks 4,770 prefixes of 30 schedules by direct counting, including a separate small-width witness for $r=3$. In the four smallest boundary examples it also starts at the empty set and explores every subset reachable while keeping all prefix cuts strictly below the claimed lower bound. No such search reaches the full set.

| $n$ | $r$ | Maximum allowed for the search | Reachable sets including empty |
| ---: | ---: | ---: | ---: |
| 6 | 3 | 5 | 32 |
| 7 | 3 | 5 | 39 |
| 8 | 4 | 9 | 1,237 |
| 9 | 4 | 9 | 1,566 |
