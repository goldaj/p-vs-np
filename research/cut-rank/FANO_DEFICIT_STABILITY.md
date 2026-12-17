# Stability: bounded non-Fano rank at every fixed deficit

For a fixed subcubic C4-free binary matrix, let δ = 21r − 4E. Remove zero rows and columns, and remove every connected Fano incidence component. If the remaining rank is r', then **r' ≤ 233δ**. This written counting argument is not an end-to-end Lean theorem or a circuit separation.

Work on the remaining matrix; removal preserves total deficit. Use the notation of the [sharp charge](SHARP_SUBCUBIC_CROSSING_BOUND.md), [its strengthened zero-private penalty](SHARP_ZERO_PRIVATE_PENALTY.md), and [the exact slack identity](SHARP_SUBCUBIC_EQUALITY.md). Write z for z₀ and B for the number of unsaturated q rows with fewer than two private highs. Then B = S₁−z, S₅=s₅, and
`δ=3t+s₂+4s₄+s₅+s_*`.
The two nonnegative residuals in the sharper proof add to 4(s_*−z); the missing-private residual is S₁−2z. In particular S₁ ≤ 4s_*−2z.

## Count the protected endpoints

Every protected vertex except at most M₀ has a high edge; no high joins two protected vertices. An edge meeting a protected vertex must select the other endpoint U in its third row. Classify U.
- A low-private U contributes at most three edges, or 3B in total.
- A two-private U with no good neighbor has at most one q–q high and costs two units in D; bound its contribution by D/2.
- A two-private U with one good neighbor forces its good private row A and a second nongood private row. Both singletons use the remaining positions. The other q endpoint V of A must be selected and is unsaturated because U is unprotected. Either V has only one private high, or its second private high must use the already selected nongood row, which then is bad two-high. In the first case V's sole private high recovers U, and U has at most one q–q high, costing at most B edges; in the second case charge at most two edges per bad row.
- A clean U has the [clean-edge alternatives](GENERAL_CROSSING_BOUND_1017_193.md), even if its protected mate is dirty: the protected mate cannot be selected, and in the f₂ argument it has a good private neighbor. Unused twins contribute at most M₀; the combined f₁/f₂ charge is at most S₁/2 by the strengthened penalty.

Consequently g₁≤2M₀+D/2+4B+2t+S₁/2. With M₀≤S₅ and D=g₁−2S₁−2S₅+2s_*, this yields
`g₁≤2S₅+7S₁+2s_*+4t−8z` and `D≤5S₁+4s_*+4t−8z`.

## Count the unsaturated rows

At most D+J q–q highs meet a dirty endpoint. For a clean–clean edge the same selected-endpoint clean alternatives apply: even when neither endpoint is protected, the nonselected one still has a good private neighbor, which is all that the stronger f₂ obstruction needs. Each unused twin or charged endpoint can be used at most once in this count by its private-neighbor structure. Thus y≤D+J+M₀+S₁/2. Every unsaturated vertex is either isolated in the q–q high graph or incident to a high, so q₀≤M₀+2y≤3S₅+2D+3S₁. Inserting the bound on D gives
`q₀≤3S₅+13S₁+8s_*+8t−16z`.

Every saturated row in the stripped graph must meet a good private row also linked to an unsaturated row, or a bad two-high private row: otherwise the saturated isolation lemma gives a removed Fano component. Thus q≤q₀+g₁+2t. Using x=3q−q₀−S₁, g=q₀+S₁+S₅−s_* and p=x−g−t+s₂,
[
r'≤2q₀+4g₁+7t−2S₁−S₅+s_*+s₂
≤13S₅+52S₁+25s_*+39t+s₂−64z
≤13S₅+233s_*+39t+s₂−168z≤233δ.
]
Only the rank of the non-Fano part is bounded here; the rest of the matrix can have arbitrarily many Fano blocks. This reduces any given fixed-deficit case to a finite rank search, not necessarily a practical one.
