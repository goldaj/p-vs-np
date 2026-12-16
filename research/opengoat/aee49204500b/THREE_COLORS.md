# The three-color boundary for induced-matching cycle matrices

This is an independent follow-up to [the forest-elimination survey](README.md), not a second OpenGoat submission and not a Lean certificate.

Let a simple bipartite graph have at most three used edge colors, each an induced matching. Edges at distance one in its line graph have different colors by the matching property; edges at distance two have different colors by inducedness. Therefore:

1. All colors at a vertex of degree three are distinct. A further edge at any of its neighbors would be at distance at most two from all three and require a fourth color. A component containing such a vertex is a three-edge star.
2. All other components are paths, simple cycles, or isolated vertices. Along a cycle every three consecutive edges have distinct colors. The color word is forced to repeat with period three; bipartiteness forces even length, hence a multiple of six. Every color occurs equally often in even and odd slots.
3. On each component every integral signed color circulation is therefore zero. In the forest normal form from the survey the residual color block is exactly zero, independent of the forest chosen.

If c is the number of BC components including isolated vertices and m the number of color columns, the triple matrix has nullity c+m. The row rank is the forest size. For an original-coordinate unit minor of that rank, take the forest rows and all nonroot BC columns; the ordinary incidence block has determinant ±1 by leaf elimination. Thus no failure of a unit maximal minor is possible with three or fewer colors. In particular with three used colors and a nonempty BC graph, nullity three is impossible. A finite search for a nullity-three obstruction can omit this entire range.

Reproduce: `node three_colors.js`. It enumerates all 262,144 absent/colored assignments of the 3×3 complete bipartite graph, verifies the induced-matching condition directly, constructs potentials to test vanishing color circulation, and reports 2,800 valid assignments (1,836 with three colors used; 36 with a cycle). The general argument above does not depend on this size.
