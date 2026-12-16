# Nine variables: cap 10 is absent within three replacements of one seed

At exact width four the unrestricted minimum is [20 clauses by Jamison](JAMISON_EXACT_WIDTH_OPTIMUM.md). We study occurrence caps *at that length*. Counting 80 occurrences across nine variables gives cap at least 9. The 20 masks in the reproducer cover every nonzero assignment, avoid zero, and have degrees 11, 10, 11, 11, 11, 10, 11, 3, 2. Thus cap at most 11.

`node search_nine_cap10_radius_three.js` exhausts all replacements of up to three clauses of that seed, testing cap at most 10. For each of the 757 degree-eligible triples removed, compute the uncovered mask, enumerate additions from all 1,890 width-four cubes avoiding zero, and check remaining degree capacity. If an assignment is still uncovered and there is a feasible completion, one remaining cube covers it and can be added first. If none are uncovered, any remaining cube order suffices. Each cube covers exactly 32 assignments, giving a safe pruning bound. A solution within fewer than three replacements is included by removing and reinserting extra seed clauses. The run visited 96,305 nodes and found no witness.

This is exact only for this starting seed and radius. It does not improve the global interval [9,11], is not Lean formalization, and is not an OpenGoat submission.
