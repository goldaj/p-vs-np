# Equality in the sharp subcubic crossing bound

Under the hypotheses of [the sharp bound](SHARP_SUBCUBIC_CROSSING_BOUND.md), equality (4E=21r) holds exactly for disjoint sums of Fano incidence blocks, after zero rows and columns are removed. This is a fixed-matrix classification. The argument below is mathematical; it is not an end-to-end Lean formalization or an OpenGoat submission.

Use the notation and third-row rule in the [sharp charge](SHARP_SUBCUBIC_CROSSING_BOUND.md) and its [clean-edge lemma](GENERAL_CROSSING_BOUND_1017_193.md). A leaf cannot occur in equality: pivoting at the leaf removes one rank and at most three ones, producing a strictly smaller deficit (21r-4E). Components have additive rank and weight; since every component has nonnegative deficit, work in one nonzero connected equality component.

## All the relevant charges are tight

Let the nonnegative slacks be (s_2=p+g+t-x), (s_4=5p+3q+x+y-E-t), (s_5=3q-x-2y), (s_*=6q-g-2x-2y). Direct addition gives
[
21r-4E=3t+s_2+4s_4+s_5+s_*.
]
Thus (t=0) and each slack is zero. In deriving (s_*) the sharp charge added two nonnegative residuals, so both vanish. In particular (S_1=2z_0), (S_5=0); each unsaturated vertex has private-high/q–q-high degrees either ((2,1)) or ((0,3)), and (M_0=0). There are no distinct-endpoint escapes (f_1) and no unused twins. Equality in the clean-edge upper bound therefore saturates (f_2le3z_0): every incidence at a zero-private vertex (Z) must lead to a distinct clean unprotected twin (S) of some clean unprotected (V) matched to a protected vertex (P).

## The zero-private escape is impossible

Take a high (ZS) at such a vertex. The original third row contains it, so its unique basis expression selects exactly one of (Z,S).

* If it selects (S), its two good private neighbors (A,B) must be selected to cancel their high columns. Their singletons, together with (ZS), leave no room. Their common other endpoint is (V), which must be selected; then the mate (P) must be selected to cancel the high at (V). A good private neighbor of (P) cannot be (A) or (B), whose q endpoints are (S,V). The new high either survives or forces another singleton, contradiction.
* If it selects (Z), its other two q–q highs force both other clean twins (S_2,S_3) to be selected. Their pairs of good private neighbors are disjoint: sharing a good row would make one twin the other twin's original partner (V), which has a protected mate rather than the zero-private (Z). Each of the four distinct neighbors contributes either its singleton (if selected) or its high to the selected twin (otherwise), in addition to (ZS). This contradicts row weight at most three.

So (z_0=0). Now all unsaturated vertices have two private highs and one q–q high; these latter edges form a matching. The two tight relations in the previous derivation give (g=q_0) and hence (D=g_1).

## The matching is empty

A protected vertex cannot be selected in the third row of any edge of the matching: the required good private neighbor and its saturated neighbor already exhaust the remaining budget and force a fourth entry, as in the clean-edge lemma. If its unprotected mate were clean, the third row would have to select that mate and produce one of the clean-twin escapes. All three are impossible here (no unused twin, no one-private endpoints, no zero-private endpoint). This uses no cleanliness of the protected vertex. Each of the (g_1) protected vertices therefore has a distinct dirty unprotected mate. But (D=2U_0+U_1+P_1=g_1), so every such mate is of type (U_1).

If the third row selects a (U_1) mate, its two private highs force a good private row (A) and a one-high private row (B) (the two-high bad type is excluded by (t=0)). The two singletons exhaust the remaining budget. The other q endpoint (V) of (A) must be selected; it is unsaturated, since the mate was unprotected. Its second private high goes to a row other than the two selected ones: (B) has only one high and (A) has only one column incident to (V). That high survives or requires another singleton. Thus there are no protected vertices. With (D=0), all unsaturated vertices would be clean and unprotected. For an edge joining two of them, select either endpoint in the third row and apply the same clean-twin alternatives, now without a protected endpoint. Again none is possible. Consequently (q_0=0).

All q rows are saturated and none has a two-high private neighbor that also meets an unsaturated row (since (g_1=t=0)). The [saturated isolation lemma](GENERAL_CROSSING_BOUND_153_29.md) therefore places each such row in an isolated Fano block. A connected equality component with (q=0) would also have (x=g=t=0), so tight (s_2) would give (p=0); this is not a nonzero component. Finally, Fano blocks have rank four and 21 ones, so all their disjoint sums do give equality.
