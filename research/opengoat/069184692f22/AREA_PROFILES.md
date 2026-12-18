# AG25 area 680: symmetry reduction for an 8-by-5 anchor

This computational reduction concerns [task 069184692f22](https://opengoat.com/c/pnp/t/069184692f22), not a coverage proof or counterexample. There was no Lean or OpenGoat submission.

Number points by 5x+y and nonvertical lines by 5d+c, for y=dx+c; vertical lines have indices 25+x. Work over the field of five elements. The matrix admits a point-line pair when it is off incidence. Thus the affine group of order 12,000 acts on the 600 allowed cells and is transitive: translate the point to zero, then map a direction vector and a nonzero offset-point vector to their counterparts in a different pair. Each pair of vectors is a basis because the line does not pass through zero.

Every closed column set is an intersection of the allowed neighborhoods of its rows. The [enumerator](census.py) first computes all such intersections and then recovers each closed row set. It finds 360,905 nonempty closed rectangles. Area 40 occurs in 73,500 rectangles, 45,000 of which are 8-by-5. The 8-by-5 anchors form six orbits of sizes 6,000, 6,000, 12,000, 3,000, 12,000, 6,000. The script prints concrete representatives and checks orbit closure, disjointness and exhaustion.

Remove the fixed area-40 slot, the two area-54 slots, and the seven area-50 slots from the fourteen slots. The four remaining areas total 182. Their only sorted profiles are (40,44,49,49), (40,45,48,49), (42,42,49,49), (42,44,48,48), (44,44,45,49), and (44,45,45,48). Thus it is enough to consider 36 anchor/profile pairs.

A plain fractional relaxation without a fixed anchor cannot exclude any profile: distribute the multiplicity of each rectangle type uniformly within an affine orbit. All cells acquire equal fractional coverage 680/600 = 17/15 by transitivity, and all type multiplicities are preserved. This does not imply feasibility with one concrete anchor taken integrally, nor any integral cover. Next test: coverage constraints with an anchored rectangle fixed and exact slot-type counts.
