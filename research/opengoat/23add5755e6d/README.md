# AG25 shared-column case: exact checker for a fixed prefix

[Reading task](https://opengoat.com/c/pnp/t/23add5755e6d) · [Formal source](https://opengoat.com/c/pnp/t/ed228a1d1c8e). This note supplies an exact **two-slot checker for a given prefix**. It does not enumerate every prefix, exclude the m=0 profile, or supply a surviving ten-box prefix. No Lean certificate or OpenGoat submission is claimed.

## Exact slot semantics

Make a vertex for each uncovered zero, and separate vertices for each copy (Boolean tag) of a row or column deficit. Two ordinary vertices conflict if they have the same location with different tags, or one supplies a row and the other a column at a matrix one. Both orderings of the latter test are included. The two anchor vertices from the statement have the same unspecified location, so they must receive different colors; name the colors by the anchor tags without loss of generality.

The ordinary conflict graph either produces an odd cycle (a direct conflict certificate) or admits a two-coloring independent up to swapping each connected component. For a fixed zero anchor in slot 0, each incompatible ordinary vertex forbids just one orientation of its component. Slot 1 uses the opposite orientation convention. The two anchors are feasible iff no component is forbidden in both orientations. The implementation searches all ordered zero-anchor pairs and checks these conditions with exact component masks. Returned certificates contain explicit anchors and vertex colors; no assumption that one preferred orientation suffices. For an infeasible bipartite graph, the count of tested anchor pairs is a diagnostic; reproduce the exclusion with the checker, not by treating that count as a proof object.

The checker evaluates only the color/anchor condition. The caller must separately ensure the prefix has legal closed rectangles, the correct area/roles and all earlier quotas. `python test_slots.py` compares with direct enumeration of both-color assignments and anchor options for 125 bounded independent fixture prefixes.

## Necessary conditions in the no-middle-visit case

The openings share only column 28. With zero middle visits, there are two deficit copies of 28; the identity rule forces them into different slots. Neither slot can receive a row where column 28 is a one. These are rows 15–19 in the given matrix, absent from both openings. Therefore the middle prefix must already cover all 120 zeros in these rows and visit each at least three times. This conclusion retains cell and row identities.

The prefix must have a 3×15 rectangle and total area 482–486. To see the bounds, a height-three candidate has area at most 45 among eligible closed shapes (enumerated from the source matrix), resulting in a total at most 45+9·49. The source constraint for it requires total area at least 572−2·45. A 3×14 or any other rectangle of area at most 44 is incompatible with these two bounds. The allowed areas 45, 48, 49 give profiles (#45,#48)=(1,0…4) or (2,0). This reproduces the area restriction, not an exclusion.

`solve.py` and `log.txt` record an exploratory integer-programming **relaxation**, with repeated rectangles allowed. It stopped without a witness in the remaining totals 482–486; this timeout is not infeasibility or a certificate. Next, preserve the projected row/column and repeated-deficit identities in any compressed search; verify a candidate against the exact slot checker.

## A prefix that passes the relaxation but fails closure

A bounded heuristic run (seed 121843; 100 restarts × 10,000 single-box proposals) found [a specific prefix](best.tsv) with areas 49 repeated eight times and 45 repeated twice (total 482), a height-three box, and zero middle visits at column 28. Rechecking the original matrix confirms that all ten rectangles are closed, all basic row/column and area constraints hold, and all 120 zeros in rows 15–19 are covered with at least three visits per such row. This is a genuine relaxation witness, **not** a surviving prefix for the full reading task.

The exact checker finds the three uncovered zeros (1,0), (0,6), (5,15). The crossed cells (1,6), (0,15), and (5,0) are matrix ones, giving a triangle of forced opposition. No anchor choices can put these three residual vertices into two slots. This is a small certificate against this one prefix; one failed prefix cannot exclude the profile.

To reproduce the heuristic, generate records `rowmask colmask area isHeightThree` from the `can` list in `solve.py`, restricted to areas 45,48,49; run `g++ -O3 -std=c++17 hunt.cpp -o hunt && ./hunt` in the same directory. Check `best.tsv` as a list of ten masks, with least significant bit = index zero. A useful next search can enforce a clause for each observed triangle: at least one of its residual zero cells must already be covered by the prefix.

## Iterating exact triangle cuts

The [optional heuristic](lazy_driver.py) adds the exact necessary disjunction “cover at least one vertex of this odd cycle” for each failed candidate (here each vertex encountered was a concrete zero cell). Run after preparing the same candidate bank: `g++ -std=c++17 -O3 lazy_hunt.cpp -o lazy_hunt && python lazy_driver.py`. This is a soft-penalty search, not an exhaustive solver; the independent final audit checked cut satisfaction rather than relying on the objective.

[24 iterations](lazy.log) produced necessary-condition prefixes, all rejected by the full slot checker with triangles. The [last candidate](lazy_best.tsv) satisfies all [24 accumulated cuts](cuts.txt) but remains invalid: (1,13), (0,1), (5,5) give another odd cycle. This illustrates why a finite list of known triangles does not certify a surviving prefix. It does not show that the full m=0 problem is infeasible.

## Variant with at least two middle visits to column 28

A separate run allowed rectangles containing column 28 and imposed at least two visits as a necessary condition, removing the column's residual deficit. The bad-row full-coverage condition used for m=0 was not imposed here. Forty iterations generated necessary-condition prefixes, all yielding a witnessed triangle under the exact slot check. The independently checked [final candidate](m2plus/lazy_best.tsv) has ten middle boxes, exactly two visits, and area 485; it satisfies all [40 known triangle cuts](m2plus/cuts.txt) but fails on uncovered zeros (1,15), (0,9), (4,1). Hence neither the absence of the shared-column deficit nor the finite cut list certifies a surviving prefix. See [trace](m2plus/log.txt). The run is heuristic and supplies no exclusion over all prefixes.

Reproduce with the generation block from `solve.py`, allowing nonzero column masks that contain 28, retaining 45,48,49 as before. In a separate directory with that `candidates.tsv`, `slots.py`, and the same `solve.py` prefix through matrix and band definitions, run `g++ -std=c++17 -O3 hunt.cpp -o lazy_hunt`, `./lazy_hunt 184411`, copy `lazy_best.tsv` to `best.tsv`, then `python driver.py`. Use a fresh directory without an old cut file.

## Variant with exactly one middle visit to column 28

Now one column-28 deficit remains. Every uncovered cell or row-deficit obligation carrying a row 15–19 must share the other slot, since those rows have a one in column 28. Each such row therefore needs at least two visits: one visit leaves two copies of that row obligation, which cannot share a slot. The visits test is necessary, not sufficient, because all remaining entries in that forced slot must also agree on crossed zeros.

The [40-iteration run](m1/log.txt) fixes exactly one visit and uses this two-visit lower bound, then calls the same exact verifier. Its [last candidate](m1/lazy_best.tsv) has ten boxes and area 484 and hits all [40 known triangle cuts](m1/cuts.txt), but the new residual triangle (1,10), (0,14), (6,25) rules it out. None of the observed candidates survived; this still does not exclude the profile. Reproduce in a separate fresh directory as in the two-or-more variant, using the m=1 source files and initial seed 184511. Do not mix the cut files across restarts without checking each constraint's scope.
