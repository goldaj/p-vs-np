# A stronger rank bound for C4-free subcubic matrices

Let B be a binary matrix of rank r over F₂, with at most three ones in each row and column and no all-one 2×2 submatrix. If E is its number of ones, then **E≤117r/22**. This is a fixed-matrix statement, not an obstruction for sums of products across unrestricted varying cuts.

Pick a row basis. A nonzero column is private if its basis restriction has weight one. Otherwise spread its total degree over its basis incidences as charge; the maximum per incidence is 1.5, achieved only when there are two basis incidences and one nonbasis incidence. Call such a shared column high. A row is private-bearing if it has a private column. No high column joins two private-bearing basis rows: its third row would select exactly one endpoint in its unique basis expression, hence hit that endpoint's private column as well, creating an all-one 2×2.

Let p count private-bearing basis rows and q the others. If a private-bearing row has x_i high links it has charge at most 5+x_i/2. With one private column, use charge at most three there and at most one on the remaining shared columns except high links. With two or more private columns, those private columns have equal full column vectors (equal on the basis), hence each degree is one by the forbidden 2×2; the same bound follows. A row with x_i=2 and without a degree-three private column actually loses at least one unit from this bound. Call a row good if x_i=2 and it has a degree-three private column. Let g count good rows and t count the other private-bearing rows with x_i=2. A row without a private column has charge at most 4.5. If x=sum x_i, then
`E ≤ 5p+4.5q+x/2−t` and `x ≤ p+g+t`.

Call a private-less row saturated if it has three high links to private-bearing rows. A good row cannot be joined to two saturated rows N₁,N₂. Indeed, take one of the two nonbasis rows containing its private coordinate. Its expression selects the good row and N₁,N₂: otherwise one of the shared coordinates survives and makes a 2×2 with the good row. With at most two selected private-bearing rows, each selected Nᵢ already requires two selected private neighbors to avoid a 2×2 with Nᵢ; then one uncanceled high coordinate remains at each Nᵢ. These are distinct, and together with the two private coordinates contradict the degree bound. With three private-bearing rows selected, no shared coordinate can survive. The selected private-bearing rows are then the three high neighbors of both N₁ and N₂. Their fixed private coordinates determine the entire nonbasis row. This permits at most one such row (duplicates of degree three violate the 2×2 constraint), contradicting that the good private column has two nonbasis incidences.

Each good row therefore uses at least one high link to an unsaturated private-less row. If q₀ counts the unsaturated rows, then g≤2q₀ and x≤3q−q₀. Hence
`x/2−t ≤ min((p+g)/2, 1.5q−g/4)`.
The first bound is at most p; taking one third of it plus two thirds of the second yields p/6+q. Consequently
`E ≤ min(6p+4.5q, (31/6)p+5.5q)`.
For fixed p+q, the two expressions intersect at q=5p/6, where their common value is (117/22)(p+q); on either side the smaller is no larger. This proves the claimed bound.

The 7×7 Fano incidence matrix, with point and line indices the seven nonzero binary triples and incidences defined by zero dot product, has E=21, rank four and is C4-free. The exact bitmask elimination gives four pivot rows (25,42,76,120), so E/r=21/4. The bound is not asserted sharp and was not checked in Lean.

For a fixed balanced cut whose crossing matrix obeys these assumptions this gives rank ≥22E/117. Relative to that particular cut, s vertex exchanges lose at most 2s rank (delete the altered rows and columns). This does not control the rank contributions of terms whose cuts are far away.
