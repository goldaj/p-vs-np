# Direction constraints strengthen the AG(2,5) rank bound

**Result.** Any cover of all 576 nonincidences off the origin by 13 legal rectangles has total area at least **591** (at least **15** duplicate incidences). This is an analytical follow-up to the rank obstruction in [RANK_OBSTRUCTION.md](RANK_OBSTRUCTION.md); it is not Lean-certified, is not a new OpenGoat submission, and does not settle the unrestricted cover problem.

Work over the rationals. The 24 rows of the nonincidence matrix (N) are independent, by the Gram argument in the linked report. Let (S) be the sum of the 13 rectangle indicators, (E=S-N), (D) the sum of entries of (E), and (e=\operatorname{rank}(E)). Each row of (N) contains four nonincidences per parallel family of five lines, and five nonincidences among the six lines through the origin. Define (P) on row vectors by subtracting the sixth family total from each of the first five, then appending four times the origin-line total minus five times the sixth family total. Thus (NP=0).

Write (h=\operatorname{rank}(EP)). Then
[
\operatorname{rank} S \ge 24-e+h .
]
Indeed, the sum of the row spaces of (S,E) contains the 24-dimensional row space of (N), and its image under (P) contains the (h)-dimensional image of the row space of (E). It has dimension at least (24+h) and at most (\operatorname{rank}S+e). Hence a 13-rectangle cover needs (e-h\ge11).

Choose (e) independent rows of (E). Every chosen row uses at least one unit of the total mass (D), so at least (2e-D) chosen rows use precisely one. They are distinct column units by independence. Their images under (P) span a subspace of dimension at most (h). For any set of (s) distinct column units, its images have rank (r\ge\min(6,\lceil s/4\rceil)): if the represented directions number (d\le5), the first five coordinates have rank (d). If none of these directions contains both an origin line and an off-origin line in the set, each contributes at most four units. If one direction contains both, the additional coordinate adds rank one, and for (d\le4) there are at most (5d\le4(d+1)) units. The case (d=5) with both types has full rank six. If all six directions occur, select one unit per direction; the only relation among their first five coordinates has all coefficients equal, but their last coordinates sum to (4t-5\ne0) for the integer number (t) of selected origin lines. This gives rank six.

The resulting necessary inequality is
[
 e-\min(6,\lceil(2e-D)/4\rceil)\ge11,quad 11\le e\le D.
]
For (D\le14), the rightmost bound leaves only (11\le e\le14); at (D=14) the left-hand side is respectively (9,9,10,10), and reducing (D) cannot increase it. At (D=15) the only feasible rank is (e=15), forcing 15 unit entries in distinct rows and columns. The projections of these duplicated columns have rank four; the direction constraints imply they lie either in exactly three parallel families (five per family), or in exactly four families, each containing only one of the two types. In the four-family case all columns are off-origin (using even one origin-only direction permits at most 13 columns). This describes necessary equality structure only, not existence.

The direction constraints use only the incidence geometry of the official affine plane, not a presumed cover or opening. The initial rounded-down lower bound was 587; the argument above excludes another four total-area levels.
