# Fixed crossing-matrix maxima at ranks 77–90

Use the [clean-edge dimension bound](CLEAN_EDGE_SLACK_AND_ODD_RANKS.md), the [earlier exact cases](EXACT_RANKS_SIXTY_FIVE_THROUGH_SEVENTY_SIX.md), and the [known cubic ratio](CUBIC_LITERATURE_BRIDGE.md). The stated exact values are attained by adding a Fano block to the known optimum four ranks lower.

| Rank | 77 | 78 | 79 | 80 | 81 | 82 | 83 | 84 | 85 | 86 | 87 | 88 | 89 | 90 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper | 402 | 408 | 414 | 420 | 423 | 429 | 435 | 441 | 444 | 450 | 456 | 462 | 465 | 471 |
| Exact? | yes | yes | upper only | yes | yes | yes | upper only | yes | yes | yes | upper only | yes | yes | yes |

The two-block recurrence in the preceding note gives the upper row for all proper disconnected partitions. For the connected exclusions first discard leaves and overlapping degree-two supports, by the already established upper bounds one and two ranks below. The minimum shores for the excess E candidates are respectively 135,137,139,141,142,144,146,148,149,151,153,155,156,158. The 198A+10B inequality excludes all connected excess candidates except at 77,81,82,85,86,89,90, forcing both shore sizes equal to the respective listed minimum. At odd ranks 77,81,85,89 cubic excess values 405,426,447,468 violate the known cubic 21/4 ratio. At rank82 the dimension inequality already removes E430.

## The remaining squares

Write a,d,b,kp,ks and s as in the [quantitative slack analysis](QUANTITATIVE_PRIVATE_SLACK.md). Here a counts high q–q pairs; defects d, b, kp, ks cost at least 52,26,26,47 respectively in the margin 61s−14(3q−p). At r=4k+1 that margin is 5s−42; at the indicated r=4k+2 it is 5s−84.

| Rank | Excess E left | Allowed s bound / cases |
|---:|---:|---|
| 77 | 403,404 | ≤17; pure, or one b/kp |
| 81 | 424,425 | ≤18; also one ks at s18 |
| 82 | 431 | s17, pure |
| 85 | 445,446 | ≤19; also two b/kp or one d at s19 |
| 86 | 451–453 | s17–19, pure |
| 89 | 466,467 | ≤20; two b/kp or one d possible at s19 or s20 |
| 90 | 472–474 | s17–20, pure |

In the pure odd-rank case, g≥2a+3, capacity allows j=2a−q0≤3, and the sum of repeated q–q incidences is j. At least g1−D−j≥6+j clean protected–unprotected edges then need failure witnesses. There are at most D/2 dirty-pair failures; there are no unused clean twins; at most one q–q degree-three vertex exists if j≥2, yielding at most three twin failures, and none when j≤1. Since D≤a−6−2j and a≤20, this is strictly too few. In the pure even-rank case g≥2a+6, j≤1, and D≤a−12−2j, so at least 12+j clean edges cannot be matched to the possible dirty-pair failures. No vertex has q–q degree three for j≤1.

For one b/kp incidence, g≥2a+6, and the total number of unsaturated vertices is q0=2a+1−j with j≤2 (a≤19). At most one unsaturated vertex lies off the high q–q graph; all but at most j high pair incidences have distinct endpoints. Thus at least g1−1−D−j≥9+j clean protected–unprotected edges must be assigned. The dirty pairs contribute at most D/2, plus at most one unused twin and at most three matched-twin failures. For j≤1 there cannot be a q–q degree-three vertex; a zero-private-high endpoint is possible only if a repeated endpoint also uses the additional defect, in which case at most two matched-twin failures use it. If j=2, the capacity inequality forces a=19, g1=20 and the additional incidence at a separate protected vertex. There is then no free clean unprotected twin, and at most three matched-twin failures. In all cases D≤a−9−2j gives strict contradiction. A lone ks yields g≥2a+6 with pure q–q incidences; at a≤19, q0=2a is forced, so the even-style matching contradiction applies.

Finally, two b/kp defects or one low q–q pair, possible only at s19 or s20, yield g≥2a+9 and q0=2a+2 (capacity slack at most six). Every high-edge endpoint is distinct, and the two extra unsaturated vertices are distinct from these endpoints, each with two private highs. At least g1−2−D≥12 clean edges need witnesses. Dirty-pair failures plus at most two unused twins cannot reach twelve, since D≤g1−14≤6. There are no zero-private-high twins' partners. This handles the last two squares.

This is fixed-matrix mathematics. The cubic theorem is credited prior work; the near-cubic exclusions use the private charging and exact finite partition calculations. No claim is made of a full Lean formalization, an OpenGoat submission, or a complexity-class separation.
