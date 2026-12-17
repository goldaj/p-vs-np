# Fixed crossing-matrix maxima at ranks 91 to 104

Continuing [the rank-90 note](EXACT_RANKS_SEVENTY_SEVEN_THROUGH_NINETY.md), the upper bounds in ascending order from rank 91 to 104 are
`477,483,486,492,498,504,507,513,519,525,528,534,540,546`.
These are attained at ranks **92,93,94,96,97,98,100,101,102,104**, by appending one Fano block to the previously established optimum four ranks lower. The entries at 91,95,99,103 are upper-only. The disconnected two-block recurrence yields the same upper list.

Above each candidate maximum, discard leaves by the preceding-rank upper bound and overlaps of degree-two supports by the rank-two-less upper bound. Using the [strong connected dimension inequality](CLEAN_EDGE_SLACK_AND_ODD_RANKS.md), all connected excess candidates are excluded except at 93,94,97,98,101,102; each exception is restricted to the square with the least shore size. The known cubic ratio independently excludes cubic cases E489 at rank93, E510 at rank97, E516 at rank98, E531 at rank101 and E537 at rank102.

| Rank | Excess values left | Shore size | Largest s |
|---:|---|---:|---:|
| 93 | 487,488 | 163 | 21 |
| 94 | 493–495 | 165 | 21 |
| 97 | 508,509 | 170 | 22 |
| 98 | 514,515 | 172 | 21 |
| 101 | 529,530 | 177 | 23 |
| 102 | 535,536 | 179 | 22 |

The private lower bound gives the last column. Use the notation of the [strong bound](CLEAN_EDGE_SLACK_AND_ODD_RANKS.md): high q–q pairs a, low q–q pairs d, other incidences b, and deficiencies kp,ks. The budget margin is 5s−42 at odd ranks and 5s−84 at the even ranks shown. Defects other than a cost respectively 52,26,26,47 per unit in this margin. Thus it suffices to check these cases.

### Pure and singleton-only cases

For a pure odd case g≥2a+3, a≤23, and the number j of repeated q–q incidences is 2a−q0≤4 by capacity. There are at least 6+j clean protected–unprotected edges requiring witnesses. Set d3 equal to the number of q–q degree-three vertices. Each has no private highs and contributes two units to D; at most floor(j/2) such vertices occur. Therefore dirty-pair failures and matched-twin failures together account for at most D/2+2d3, since f1≤(D−2d3)/2 and f2≤3d3. No unused-twin failures occur. With D≤a−6−2j this is strictly less than 6+j for a≤23. In a pure even case, or a singleton-only odd case, g≥2a+6, capacity gives j≤1, and D≤a−12−2j. That is stronger and similarly impossible.

### Cheap incidences

For one b/kp defect in an odd case let ℓ=2a+1−q0. Capacity with g≥2a+6 gives 0≤ℓ≤2 (a≤22). At most one unsaturated vertex lies off the high q–q graph; repeats j≤ℓ. Hence there are at least 9+ℓ clean protected–unprotected edges: subtract at most one protected spare and at most D+j spoiled incidences from g1 and use D≤g1−10−2ℓ. When ℓ=0 no zero-private endpoint is possible; when ℓ=1 at most one degree-two repeat can share the defect (at most two matched-twin failures); when ℓ=2 at most three such failures (either one degree-three endpoint or one repeat plus the extra defect). At most one unused twin and D/2 dirty pairs are possible; with D≤12−2ℓ none of these bounds reaches 9+ℓ.

For two cheap defects at odd rank (either two b/kp, or one low q–q pair) let ℓ=2a+2−q0. Now g≥2a+9, a≤20, so ℓ≤1, repeats j≤ℓ, and D≤g1−14−2ℓ≤8−2ℓ. At least 12+ℓ clean edges need witnesses. At most two unused twins can exist. A zero-private endpoint requires a repeat plus one other defect, or two other defects on one vertex, so there is at most one such endpoint and at most two matched-twin failures. Together with D/2 dirty pairs this is too few.

The mixed cheap+ks odd case occurs only at rank101, s23,a21. The lone cheap even case occurs only at rank102, s22,a21. Each forces g≥2a+9; capacity is tight at q0=43,g1=22,g=51. The high edges are a matching, and the additional unsaturated vertex is protected. Every unsaturated vertex has two private highs and D=6, so there are at least fifteen clean edges with at most three possible dirty-pair failures and no usable clean twin.

These computations verify only the fixed-matrix extremal quantities; the graph proofs are not fully formalized in Lean and do not resolve a complexity separation.
