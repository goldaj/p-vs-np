# Sharp universal crossing bound for subcubic C4-free binary matrices

Let M be a binary matrix over F₂ with every row and column of weight at most three and no all-one 2-by-2 submatrix. Write E for the number of ones and r for its binary rank. Then

**E ≤ 21r/4.**

This is sharp: a Fano incidence block has 21 ones and binary rank four, and ranks and weights add in disjoint block sums. Hence the exact maximum is 21r/4 for every r divisible by four, without a finite cutoff. The [older 21/4 theorem for fully cubic matrices](CUBIC_LITERATURE_BRIDGE.md) follows from strict availability codes; the counting below also allows defective degrees on either shore. We make no priority claim for the broader result and no claim that every irregular equality case has been classified.

## Counting the clean edges without charging the same defect twice

Use notation from [153/29](GENERAL_CROSSING_BOUND_153_29.md) and [1017/193](GENERAL_CROSSING_BOUND_1017_193.md). In a row basis, r=p+q: p private-bearing rows, q other rows. A high is a two-incidence basis column of full degree three. There are x highs between the two kinds of row, and y highs between two q rows. Saturated q rows have three private highs; the other q₀ rows have at most two. Let g be the number of good private rows, t the bad two-high private rows, and g₁ the number of good private rows with a saturated neighbor, equivalently the number of protected q vertices. An unsaturated vertex is clean if it has two good private neighbors. With U₀,U₁ the unprotected vertices with zero or one good neighbor and P₁ the dirty protected vertices, set D=2q₀−2g+g₁=2U₀+U₁+P₁. Let z₀ count unsaturated vertices with zero **private highs**, so z₀≤U₀.

Define S₁=3q−q₀−x, the total unused private-high capacity relative to two for unsaturated vertices, and S₅=3q−x−2y, missing high incidences relative to all q slots. In the graph of q–q highs let M₀ count unsaturated vertices of degree zero and J be the sum of degree−1 over vertices of positive degree. We have:

- M₀≤S₅: each such vertex has at most two highs.
- J≤S₁: a vertex with k≥2 q–q highs has at most 3−k private highs, leaving at least k−1 unused private slots.
- 2z₀≤S₁: a zero-private vertex uses none of its two slots.

No high joins two protected vertices, so at least g₁−M₀ edges meet a protected vertex. At most (D−z₀)+J edges touch a dirty endpoint: there are U₀+U₁+P₁ = D−U₀≤D−z₀ dirty vertices, and repeated incidences contribute at most J additional edges. Therefore at least **g₁−M₀−D+z₀−J** high edges go from a clean protected to a clean unprotected vertex.

Apply the earlier clean-edge argument. Every one of these edges has either an unused clean twin, a distinct-endpoint failure, or a zero-private-high failure.
1. An unused clean twin consumes a distinct vertex counted by M₀.
2. In a distinct-endpoint failure the other endpoints of the two selected good private neighbors are different. Each has exactly one private high: another private high would survive unless a third private singleton were selected, giving a fourth entry in the relevant original row. The two endpoints are unique to this failure (their sole good neighbor determines the clean unprotected vertex, whose unique q–q high determines the edge). If f₁ counts these failures, they consume 2f₁ units of S₁.
3. In a zero-private-high failure, a clean twin already has a q–q high, and its other endpoint has zero private highs. The twin determines the clean unprotected vertex; the charged incidences at that other endpoint are therefore distinct. Thus the f₂ such failures number at most 3z₀.

The distinct-endpoint and zero-private vertex classes are disjoint, so 2f₁ + 2z₀ ≤ S₁. Consequently f₁+f₂≤S₁/2+2z₀. Combining the lower and upper counts for the clean edges gives

`g₁ ≤ D + 2M₀ + J + S₁/2 + z₀ ≤ D + 2S₅ + 3S₁/2 + z₀.`

In the first inequality the dirty-endpoint correction D−z₀ is essential: a zero-private endpoint is one dirty vertex, not the two units it contributes to D. Substitute the definitions to obtain

`4g + 7x + 8y ≤ 21q + q₀ + 2z₀.`

Adding x+q₀+2z₀≤3q cancels q₀,z₀ and yields **g+2x+2y≤6q**.

## Finish

Add x+2y≤3q and x−g−t≤p to get 4x+4y−t≤p+9q. The previous charging inequality E+t≤5p+3q+x+y then gives **4E+3t≤21(p+q)**, as claimed. The [Lean file](OptimalSubcubicCrossingCharge.lean) checks only this arithmetic implication from the stated premises, not the graph-counting argument. All statements concern a fixed matrix, not a family of terms on unrestricted varying cuts, and not a P vs NP separation.
