# The unit deficit is impossible at rank 1 modulo 4

For any subcubic C4-free binary matrix, the [sharp crossing bound](SHARP_SUBCUBIC_CROSSING_BOUND.md) gives D_total = 21r − 4E ≥ 0. This note excludes **D_total = 1**. Thus, for rank r = 4k+1, the universal bound improves to **E ≤ 21k+4**, compared with the Fano-plus-star construction at 21k+3. This does not resolve the remaining single-edge gap. It is a written graph argument with earlier exact finite cases, not a fully Lean-formalized or OpenGoat result.

Remove zero rows/columns and all equality components, which are Fano by the [equality classification](SHARP_SUBCUBIC_EQUALITY.md). Deficit is additive, so the remaining nonzero matrix is a single connected component of deficit one. Use the same basis notation and slack identity as in the equality proof. Nonnegativity forces t=s4=0. The case s2=1 is [excluded separately](SMALL_DEFICIT_RIGIDITY.md), since a leftover rank-one component cannot have deficit one.

## The s5 allocation is impossible

Suppose s5=S5=1 and s*=0. The derivation of the sharp bound is tight: S1=2z0, all clean-edge counts are tight, M0=S5=1, and each zero-private endpoint must supply all three f2 incidences of the old bound. The [stronger f2≤z0 bound](SHARP_ZERO_PRIVATE_PENALTY.md) forces z0=0. Thus the q–q graph on the unsaturated rows is a matching except for one isolated vertex. Tightness uses that vertex as an unused clean unprotected twin, so every protected vertex is matched. From x=3q−q0 and x+2y=3q−1, tight s* gives g=q0+1 and D=g1−2. There are at least g1−D=2 clean protected–unprotected matching edges, but only one unused twin and no f1 or f2 alternatives. Contradiction.

## The s* allocation leaves a bounded core

The only remaining allocation has S5=s2=0 and s*=1. Put b equal to the number of unsaturated q rows with one private high. Then S1=J=b+2z0, g=q0+S1−1 and D=g1−2S1+2. The clean-edge lower count is at least S1+z0−2; its upper is at most floor(b/2)+z0 using f2≤z0. Hence ceil(b/2)+2z0≤2. If z0=1 then b=0 and exactly one f2 escape is required.

To exclude this exception let ZS be the charged high, and R1,R2 the other neighbors of Z. The third row hitting ZS selects Z, as in the f2 improvement. This forces R1,R2, each with two private highs. They must share their pair of private neighbors, or three distinct private rows would each force a position besides ZS. The shared rows are good since t=0. Consider instead the third row of ZR1. Choosing Z forces S and R2, whose private-neighbor pairs are disjoint: S's two good private rows also reach its original twin V, matched to a protected endpoint, not R2 matched to Z. That costs more than three entries. Choosing R1 forces its two good rows, then R2, then Z to cancel ZR2, contrary to choosing exactly one endpoint of ZR1. Thus z0=0.

Now f1 is also impossible. The third row selecting a clean V forces its two good private neighbors A,B and the two distinct other endpoints S,T. The designated high and the two private singletons exhaust the row budget. Any additional selected q vertex has at least one private high distinct from those of A,B, which already have q endpoints exactly V,S and V,T. This would produce a fourth position. Yet each of S,T has one private high and hence two q–q highs since S5=0. Neither can use V because clean V's only q–q high is the designated high; S,T can share at most one q–q high. Hence some high survives. This works for a clean–clean edge even without a protected endpoint, selecting whichever endpoint occurs in the third row.

Consequently there are no clean–clean q–q edges: f1 is impossible, an unused twin is impossible by S5=0, and f2 is impossible by z0=0. The clean protected–unprotected lower count b−2 now implies b≤2.

## Counting the remaining vertices

D=g1−2b+2. Assign an edge incident to a protected q to its other endpoint U; there are at least g1 such edges and no protected–protected ones. A one-private U receives at most two edges, giving at most 2b. A two-private U with no good neighbor has degree one in the q–q graph and contributes two units of D, giving at most D/2. For a two-private U with one good neighbor, the third row must select U (the protected endpoint cannot be selected), then its two private neighbors. The other q endpoint of the good neighbor must have only one private high, or a further high survives or needs an extra singleton. Each such one-private endpoint identifies only one possible U, giving at most b. A clean U is impossible. Thus g1≤D/2+3b, so g1≤4b+2.

Since all q–q edges meet a dirty vertex, y≤D+b, counting excess degree at the b one-private vertices. Thus q0≤2y≤6b+8. Each surviving saturated vertex meets a good double-high private row or it belongs to a removed Fano block. Such a good row links at most one saturated vertex; therefore q≤q0+g1. From tight s2, p=x−g=3q−2q0−2b+1, so r≤2q0+4g1−2b+1≤26b+25≤77.

## Finite exit

The remaining rank is 1 modulo 4. Rank 1 has at most three ones. At rank 5 a putative E=26 has no leaf (rank four upper 21 plus at most three), no overlap of degree-two supports (rank three upper 15 plus at most nine), and both shores at least nine. The [dimension bound](CLEAN_EDGE_SLACK_AND_ODD_RANKS.md) gives 1872≤1825, impossible. Even without connectedness a split achieves at most 25 from the smaller sharp bounds and rank one bound.

The existing exact rank bounds at 9,13,17,21,25,29 and the [tables through 49](CLEAN_EDGE_SLACK_AND_ODD_RANKS.md), [through 64](EXACT_RANKS_FIFTY_TWO_THROUGH_SIXTY_FOUR.md), [through 76](EXACT_RANKS_SIXTY_FIVE_THROUGH_SEVENTY_SIX.md) and [rank 77](EXACT_RANKS_SEVENTY_SEVEN_THROUGH_NINETY.md) all lie below floor(21r/4) in residue one. These exhaust the remaining ranks through 77. No deficit-one component exists.
