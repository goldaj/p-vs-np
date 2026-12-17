# A strengthened fixed-matrix crossing bound: 153/29

Let a binary matrix over F₂ be C4-free (no all-one 2 by 2 submatrix), with row and column weights at most three. Write E for the number of ones and r for the rank. Then **29E≤153r**. This improves the [previous 117/22 bound](https://github.com/goldaj/p-vs-np/commit/44adb0bef18925c4a7b91af7bb4b18e8e021d0cf). It applies to a single matrix, not a family of terms on unrestricted varying cuts.

Use the previous charging notation: p private-bearing basis rows, q other basis rows, q₀ unsaturated private-less rows; a high column has two basis and one extra incidence; x counts the links from private-bearing rows to such high columns. A saturated private-less row has three high links to private-bearing rows. A good private row has two high links and a cubic private singleton; g counts good rows, t counts other private rows with two high links. Let g₁ count good rows with a high to a saturated row. The previous argument excludes a good row joined to two saturated rows.

## Two locality constraints

**One such good neighbor per unsaturated row.** If unsaturated U has good private neighbors A,B each linked elsewhere to a saturated q, take the third row hitting U–A. The row chooses U, not A, in its basis expression: choosing A would also hit its private singleton, causing a rectangle. It must choose B to cancel U–B and therefore hits B's singleton; it must choose the saturated neighbor S of B to cancel S–B. Each of the other two private neighbors of S contributes a distinct singleton if chosen or its surviving S-high otherwise. Together with U–A and B's singleton these are at least four entries, impossible.

Call U protected when it has a good private neighbor linked to a saturated row. The protected rows are counted by g₁, by the first constraint and the earlier two-saturated exclusion. The total good-row links to unsaturated rows is 2g−g₁, hence at most 2q₀.

**No q–q high between protected rows.** Its third row selects one of its endpoints, say protected U. It must choose its good private neighbor A to cancel U–A, and choose A's saturated neighbor S to cancel S–A, because A's singleton is now present. The two other private neighbors of S then contribute two entries in addition to the designated q–q high and singleton A, again impossible.

## Exact coefficients

Let y count q–q highs. They all meet unprotected unsaturated rows. If bP counts private highs on protected rows, then bP≤2g₁, and the number of private highs on unprotected unsaturated rows is x−3(q−q₀)−bP. Their remaining capacity gives
`y ≤ 3(q₀−g₁)−[x−3(q−q₀)−bP] ≤ 3q−x−g₁`.
The private charge remains at most 5p+x/2−t. The nonprivate charge is at most 3q+(x+2y)/2. This gives
`E≤5p+3q+x+y−t≤5p+6q−g₁−t`.

Take a weighted sum of the following nonpositive expressions:
- weight 6: x+q₀−3q;
- weight 7: x−p−g−t;
- weight 1: g+t−p;
- weight 3: 2g−g₁−2q₀;
- weight 26: E−5p−9q/2−x/2+t (the prior charge);
- weight 3: E−5p−6q+g₁+t.

The sum is `29E+23t−153(p+q)≤0`. The [Lean certificate](StrongCrossingCharge.lean) checks this arithmetic implication from the six inequalities, not the combinatorial premises; it was checked with Lean 4.36 on the cloud, with axiom report `propext`, `Quot.sound`. Since t≥0 and p+q=r, the upper bound follows. At r=20 this is 105; five rank-four Fano blocks attain 105. No OpenGoat submission is claimed.
