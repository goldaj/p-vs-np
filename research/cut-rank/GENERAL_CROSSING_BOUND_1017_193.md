# A stronger fixed-matrix crossing bound: 1017/193

Let (M) be a binary matrix over F₂ with row and column weights at most three and no all-one 2-by-2 submatrix. With (E) ones and rank (r),
**(193E+151t\le 1017r)** with (t) as in the [previous charge](GENERAL_CROSSING_BOUND_153_29.md). In particular (E/r\le1017/193\approx5.26943) for positive rank, improving (153/29\approx5.27586). This is a fixed-matrix estimate, not a bound for unrestricted varying cuts.

## Extra capacity inequality

Reuse the preceding notation (p,q,q_0,g,g_1,t,x,y). Each of the (q_0) unsaturated private-less basis rows has at most two good private neighbors. Call it clean if it has exactly two. Call it protected if one of its good neighbors links to a saturated row elsewhere. Protected rows are counted by (g_1). There is no high joining two protected rows. Write (P_1) for dirty protected rows, and (U_0,U_1) for unprotected rows with zero or one good neighbor. Then
[
D=2q_0-2g+g_1=2U_0+U_1+P_1.
]

Consider a high joining two clean rows. Its third row cannot select any protected endpoint in its basis expression: selecting that endpoint would force the singleton of its good private neighbor and then two more entries at the saturated neighbor, besides the designated high. For a clean-protected/clean-unprotected edge, it therefore selects the unprotected endpoint (V). For a clean-unprotected/clean-unprotected edge we need only count its two clean endpoints, without a twin. In the first case, the expression must select both good private neighbors (A,B) of (V) to cancel their high columns. Their distinct singletons and the designated high exhaust three positions. Thus their other endpoints (S,T) must be selected as well.

* If (S\ne T), each can have no further private high: such a high would survive unless its private endpoint were selected, adding a new singleton; neither of the already selected private rows can be that endpoint. So both are unprotected with one good neighbor. Each can be charged at most once, since its sole good incidence determines (V), and (V) has at most one q–q high. Call the number of these failures (f_1\le U_1/2).
* If (S=T), it is a clean unprotected twin of (V). If it has no q–q high, use its otherwise unused clean slot; distinct (V)'s cannot use the same twin because its two good neighbors uniquely recover (V). If the twin has a q–q high, the other endpoint is selected to cancel it and has no private highs (neither (A) nor (B) reaches it). That endpoint is in (U_0); charge the failure (f_2) to the twin's unique incidence on this dirty edge.

Let (y_c,y_d) be the counts of q–q highs with two clean endpoints and with a dirty endpoint, respectively, and (I) the clean unprotected incidences on dirty edges. The clean-slot count just proved is
[
2y_c\le q_0-g_1-U_1-U_0-I+f_1+f_2.
]
For dirty edges with a dirty unprotected endpoint, assign each edge to one such endpoint. Its capacity is at most 2 in (U_1), 3 in (U_0); charge twice per edge. The (f_2) incidences cancel at most an equal part of (I) within this edge class. Every remaining dirty edge is between a dirty protected row and a clean unprotected row; its contribution after deducting (I) is one, with capacity at most 2 per dirty protected row. Hence
[
2y_d-I+f_2\le4U_1+6U_0+2P_1.
]
Adding yields (2y\le q_0-g_1+3.5U_1+5U_0+2P_1\le q_0-g_1+3.5D), i.e. (4y+14g\le16q_0+5g_1).

## Exact certificate

Take the seven nonpositive residuals in [the Lean file](StrongerCrossingCharge.lean) with weights 48, 47, 5, 193, 83, 15, 3 respectively. The sum is (193E+151t-1017(p+q)\le0). The earlier inequalities are unchanged; in particular (2y+x\le3q) simply counts private-less incidences. Lean 4.36 checks this arithmetic implication (standard axioms `propext`, `Quot.sound`); the combinatorial argument above is not formalized. No official judge or OpenGoat submission is claimed.
