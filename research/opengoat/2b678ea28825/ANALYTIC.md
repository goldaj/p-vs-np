# Analytic certificate for the three-tail bounds

This replaces the finite lower-bound check in [the survey report](REPORT.md) by an elementary argument. The OpenGoat finding is unchanged; this supplement is not a second submission or a Lean verification.

On one site write an allowed factor as 1+zX, and apply the coefficient functional L_alpha with L_alpha(1)=-alpha and L_alpha(X)=1. It kills words with digit alpha and multiplies the remaining projected terms by z−alpha.

## Two sites

A pure product XY requires at least three words: with two weights their sum must vanish, and then both linear moments force the two digit vectors to coincide. On the other hand XY+c requires at least two words and can use only two if c=±1. To see the latter, both digits of each of the two words must be nonzero: a zero digit and zero corresponding linear coefficient would force the same zero in the other word, eliminating XY. With digits ±1, the zero first moments then force opposite words and equal weights (identical opposing-weight words would cancel everything). Normalizing XY gives c=±1.

A representation of pure XY using exactly three terms uses three distinct projected digit vectors (otherwise combine them and contradict the lower bound). They are affinely dependent, since the nonzero weights cancel the constant and first moments. To have a nonzero product moment, they must lie on a nonhorizontal, nonvertical line. The only such grid lines with three ternary grid points are the two diagonals, each containing (0,0).

## Three sites

With at most four words for pure XYZ, L_alpha can eliminate enough words in any one coordinate to leave at most two: if there are four, a ternary digit repeats; if there are at most three choose an occupied digit. The remaining target is pure XY, impossible. Five words suffice by adding a constant word to a fixed parity class of sign words.

For XYZ+c with at most three words, a repeated digit allows L_alpha to leave at most one word for XY−alpha c, impossible. The only other size-three case uses each ternary digit once; L_0 leaves at most two words for pure XY, also impossible. At four words a repeated digit cannot be zero for the same pure-product reason. Applying L_{±1} to a repeated digit implies c=±1 by the shifted two-site classification.

The four-word support uses no zero digit. If it has a word zero in coordinate i, it is the only one there, and L_0 at i leaves a three-word pure two-site diagonal. One surviving word is therefore zero in both other coordinates. No coordinate has repeated zero, so the original word zero at i is nonzero at both of those coordinates. Now contract at one of the other coordinates, again using L_0. The resulting pure diagonal requires a surviving word zero at i and at the third coordinate, a contradiction. Thus all digits are signs. Character inversion in the sign cube forces the weight (c+z₁z₂z₃)/8 at z, which for c=±1 supports exactly the fixed parity class.

## A general contraction recurrence

Let R(s) be the minimum for the pure s-site product, and S(s) the minimum when the constant can be chosen. Contracting each of the three digit classes in the same site gives
`R(s) ≥ ceil(3 R(s−1)/2)` and
`S(s) ≥ ceil((R(s−1)+2 S(s−1))/2)`.
Indeed the sizes of the killed classes sum to the support size; killing the zero class in the shifted case removes its constant entirely. The recurrence need not be sharp beyond the small cases and is not an exclusion of the seven-site 35-word budget.
