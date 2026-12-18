# Exact witness: enforcing coverage only by total per row is too weak

Fix the anchor with bitmasks 3247 and 822099984 and the residual area profile (40,44,49,49), two 54s and seven 50s. The retained rectangle variables are fractional. For an anchor row we require at least 19 total incidences on residual cells in that row; otherwise we require 24. This is weaker than enforcing unit coverage in each cell.

A cutting-plane row-dual pilot selected candidate rectangles, then a small primal LP produced an approximate basis. Exact rational elimination on that basis (not trusting the float solution) yielded the attached witness, 25 nonzero rectangle coefficients and common denominator 87098899817160. All closed-shore conditions, area multiplicities and row inequalities are checked with integers by `python verify_row_witness.py`. `row_primal.py` reproduces the search using SciPy and SymPy.

Exactly 287 residual cells are individually undercovered by **this witness**, despite every row passing. Hence the row-aggregated relaxation is feasible for this anchor/profile and cannot eliminate it. The witness is not a full fractional cover or an integral cover; nothing here refutes or solves the OpenGoat task. Not submitted and not formalized in Lean.
