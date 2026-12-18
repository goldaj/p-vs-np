# Simultaneous row and column marginals still allow a fractional witness

Same fixed anchor (3247, 822099984), same area profile (40,44,49,49), two 54s and seven 50s. Add **simultaneously** the required totals of covered residual cells in all 25 rows and all 30 columns. An exact feasible witness uses 34 nonzero coefficients, common denominator 802965531915741092562440. The standard-library checker verifies exact closure, all area masses, all row inequalities and all column inequalities with integers. Run `python verify_marginal_witness.py`. The construction uses float LP only to find a basis, then exact elimination.

This witness leaves 242 individual residual cells undercovered; it says nothing about whether imposing each cell is feasible. Thus using only additive row/column prices will not eliminate this specific anchored profile. No Lean certificate or OpenGoat submission.
