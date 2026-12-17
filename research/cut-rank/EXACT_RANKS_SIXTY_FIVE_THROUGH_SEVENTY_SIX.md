# Fixed crossing-matrix maxima at ranks 65 to 76

The [strong clean-edge dimension bound](CLEAN_EDGE_SLACK_AND_ODD_RANKS.md) and [the ranks through 64](EXACT_RANKS_FIFTY_TWO_THROUGH_SIXTY_FOUR.md) give the following bounds. An exact value is attained by adding a rank-four Fano block to the known rank-(r−4) witness.

| Rank | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper bound | 339 | 345 | 351 | 357 | 360 | 366 | 372 | 378 | 381 | 387 | 393 | 399 |
| Exact? | yes | yes | upper only | yes | yes | yes | upper only | yes | yes | yes | upper only | yes |

In ascending order, candidate ranges above this table and below the universal ratio are 340–342, 346–347, 352–353, 358, 361–363, 367–368, 373–374, 379, 382–384, 388–389, 394–395, 400. Each excludes a leaf by the previous rank bound and an overlap of degree-two rows by the rank-two-less bound. The minimum sizes of each shore are 114,116,118,120,121,123,125,127,128,130,132,134. Against the connected inequality 198A+10B≤339r+5E, these already exclude every candidate except at ranks 65,69,73; on those ranks the surviving graph must have equal minimal shores. The proper-split bounds in ascending order, calculated by the recurrence in the preceding note, are exactly the upper row of the table.

## The three square exceptions

For r=4k+1 with k=16,17,18 in these squares, pmax=3k, the stronger private bound gives s≥9, and the column count gives s≤15,16,17 respectively. With 3q−p=4s+3, the margin 61s−14(3q−p)=5s−42 permits only these alternatives:
1. All defects are high q–q pairs, a=s.
2. There is one extra b or kp incidence besides a=s−1 high q–q pairs.
3. At r73, margin43 is still below the cost47 of a deficient private singleton and below the cost52 of a low q–q pair or two cheap extra incidences; thus the first two alternatives are exhaustive.

In the pure case g≥2a+3, and strong capacity gives q0=2a−j with 0≤j≤2. Every unsaturated vertex touches a q–q high, and the incidence excess in this graph is j. At least g1−D−j≥6+j edges have two clean endpoints and a protected endpoint, using D=2q0−2g+g1≤g1−6−2j. Two-dirty-neighbor failures number at most D/2. A clean twin never has a free q–q slot. Its matching-other-endpoint failure needs a vertex of zero private highs, hence of q–q degree three; there is at most one, costing j=2 and accounting for at most three such failures. Even at a=17, the total possible failures is less than 6+j for every j≤2.

For one extra incidence g≥2a+6. Strong capacity forces q0=2a+1 except possibly a=16, q0=2a. In the first case the a q–q highs are a matching, with one extra unsaturated vertex and all unsaturated vertices having two private highs. At least g1−1−D≥9 clean protected–unprotected edges must be assigned, with D≤7, so dirty-pair failures cover at most 3.5 and a free twin at most one. A zero-private-high endpoint is impossible.

In the exceptional case a=16, q0=32, capacity forces g1=17. Thus each high q–q edge supplies a distinct protected endpoint, and the extra incidence supplies a distinct protected vertex not on a q–q edge. The 16 q–q edges have exactly one repeated endpoint, of degree two. D≤5, yielding at least g1−1−D−1≥10 clean protected–unprotected edges. The only possible free twin is the extra protected vertex, but a clean twin is unprotected. With no q–q degree three, zero-private-high endpoints are impossible. The at most D/2 dirty-pair failures cannot account for ten edges.

These arguments are for fixed subcubic matrices only. There is no complexity separation, Lean formalization of the combinatorial case split, or new OpenGoat submission in this note.
