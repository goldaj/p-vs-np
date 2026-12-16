# Exactly 18 clauses for unique pinning at width four on seven variables

**Result.** With seven variables and four distinct variables in each clause, unique pinning needs at least 18 clauses. The [Lean-checked 18-clause witness](WidthFourCapEleven.lean) attains 18 with degree cap 11. Since 18 clauses require 72 occurrences, some variable has at least ceil(72/7)=11: this is also the best cap. The lower-bound argument here uses exact finite enumeration and was independently checked with two implementations. It is not a Lean theorem and was not submitted to OpenGoat.

Normalize the sole satisfying assignment to zero. A clause's forbidden cube has size eight. The earlier [high-character argument](HIGHER_WIDTH_LOWER_BOUND.md) rules out at most 16 clauses. Assume 17. Let M(x) count how many forbidden cubes contain x; M(0)=0 and M(x)≥1 otherwise. Because the total cube multiplicity is 136, the nonnegative integer excess e(x)=M(x)−1 over x≠0 sums to nine.

Let χ(x)=(-1) to the power wt(x), the full seven-bit parity character. M−1 has multilinear degree at most four. Multiplying any squarefree monomial of degree at most two by χ leaves a linear combination of Boolean characters of degrees at least five. Its scalar product with M−1 therefore vanishes. The contribution at zero is −1 for the constant monomial and 0 otherwise. Equivalently:

- The excess consists of five even-weight points and four odd-weight points, repeated as necessary (the signed zeroth moment equals one).
- Their incidence sums for each bit and each pair of bits agree.

First sum the incidence equations across all singletons and ordered pairs. If e_w is the count of points of weight w, the signed moments of 1, w and w(w−1) are 1, 0 and 0. Of the 5,005 nonnegative tuples on weights 1 through 7 with total nine, exactly two pass. For each profile count multisets by weight and form a 28-coordinate integer signature (seven singles and 21 pairs). Repetition is included.

| Counts at weights 1 through 7 | Even multisets | Odd multisets | Matching signatures |
|---|---:|---:|---:|
| (0,3,1,0,3,2,0) | 49,588 | 61,985 | 0 |
| (0,4,3,0,1,1,0) | 74,382 | 163,170 | 0 |

The [standalone Python checker](width_four_seven_moment_check.py) enumerates unordered multisets with replacement, computes actual integer tuples, and verifies disjoint signature sets. A separate JavaScript check used packed 3-bit lanes (there is no carry for at most five points). Both give the displayed counts and no intersection. Therefore the required excess at 17 clauses cannot exist. This proof determines the optimum only for these seven variables; it does not extend the lower bound to n>7.
